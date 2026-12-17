import EvmShakeSlhDsa.Shake256.Code
import EthLib.Cryptography.SlhDsa

/-!
# Parametric EVM Bytecode Emitter for SLH-DSA-SHAKE (FIPS 205) and `leanSPHINCS-160-v1`
-/

namespace EvmShakeSlhDsa.SlhDsa

open EvmShakeSlhDsa.Asm
open EvmShakeSlhDsa.Shake256
open EthLib.Cryptography.SlhDsa

def cur     : Nat := 0x800
def layer   : Nat := 0x820
def tree    : Nat := 0x840
def leaf    : Nat := 0x860
def ix      : Nat := 0x880
def z       : Nat := 0x8a0
def iReg    : Nat := 0x8c0
def jReg    : Nat := 0x8e0
def sumReg  : Nat := 0x900
def node    : Nat := 0x920
def depth   : Nat := 0x940
def digest  : Nat := 0xa00
def digits  : Nat := 0xa80
def wotsTmp : Nat := 0xb00
def forsTmp : Nat := 0x1400
def payload : Nat := 0x1a00
def msgBuf  : Nat := 0x2400

def cd (a off n : Nat) : Code := push n ++ push off ++ push a ++ raw [0x37]
def takeSig (a n : Nat) : Code := push n ++ rd cur ++ push a ++ raw [0x37] ++ inc cur n
def below (reg n : Nat) : Code := push n ++ rd reg ++ raw [0x10]
def getBits (a n : Nat) : Code := rd a ++ shr (256 - 8 * n)
def retBool : Code := push 0 ++ raw [0x52] ++ push 32 ++ push 0 ++ raw [0xf3]

def address (p : Plan) (ty : Nat) (w2 w3 : Code) : Code :=
  rd layer ++ shl (if p.plusC then 168 else 224) ++
  rd tree ++ shl (if p.plusC then 104 else 128) ++ raw [0x17] ++
  push (ty * 2 ^ 96) ++ raw [0x17] ++
  (if ty == 2 then [] else rd leaf ++ shl 64 ++ raw [0x17]) ++
  w2 ++ shl 32 ++ raw [0x17] ++ w3 ++ raw [0x17] ++ wr (payload - 32) ++
  cd (payload - p.aw - p.n) 0 p.n

def thBody (p : Plan) : Code :=
  let base := payload - p.aw - p.n
  lab "th" ++ add (p.n + p.aw) ++
  (if p.plusC then push base ++ raw [0x20] ++ wr node
   else ref "thReturn" ++ raw [0x90] ++ push p.n ++ raw [0x90] ++ push node ++
        raw [0x90] ++ push base ++ go "shake" ++ lab "thReturn") ++ raw [0x56]

def thCall (len : Nat) (s : String) : Code := ref s ++ push len ++ go "th" ++ lab s

def start (p : Plan) : Code :=
  let fixed := 2 * p.n + p.sigBytes
  let hdr := 3 * p.n + p.frame.length
  let md := octets (p.a * p.k)
  let t := octets p.treeBits
  (if p.plusC then push (fixed + 40) ++ raw [0x36, 0x14, 0x15]
   else push fixed ++ raw [0x36, 0x10]) ++ br "reject" ++
  cd msgBuf (2 * p.n) p.n ++ cd (msgBuf + p.n) 0 (2 * p.n) ++
  (p.frame.zipIdx.flatMap fun (b, r) =>
    push b.toNat ++ push (msgBuf + 3 * p.n + r) ++ raw [0x53]) ++
  push fixed ++ raw [0x36, 0x03] ++ push fixed ++ push (msgBuf + hdr) ++ raw [0x37] ++
  (if p.plusC then push (hdr + 40) ++ push msgBuf ++ raw [0x20] ++ wr digest
   else ref "hmsg" ++ push p.mb ++ push digest ++ push fixed ++ raw [0x36, 0x03] ++
        add hdr ++ push msgBuf ++ go "shake" ++ lab "hmsg") ++
  getBits (digest + md) t ++ mask p.treeBits ++ wr tree ++
  getBits (digest + md + t) (octets p.leafBits) ++ mask p.leafBits ++ wr leaf ++
  set cur (3 * p.n) ++ set layer 0

def climb (p : Plan) (isFors : Bool) : Code :=
  let tag := if isFors then "f" else "x"
  let n := p.n
  lab (tag ++ "climb") ++ set z 0 ++ lab (tag ++ "up") ++
  rd ix ++ mask 1 ++ br (tag ++ "odd") ++
  copy payload node n ++ takeSig (payload + n) n ++ go (tag ++ "join") ++
  lab (tag ++ "odd") ++ takeSig payload n ++ copy (payload + n) node n ++
  lab (tag ++ "join") ++ rd ix ++ shr 1 ++ wr ix ++ inc z 1 ++
  address p (if isFors then 3 else 2) (rd z) (rd ix) ++ thCall (2 * n) (tag ++ "hash") ++
  rd depth ++ rd z ++ raw [0x10] ++ br (tag ++ "up") ++ raw [0x56]

def saveAt (base n : Nat) : Code :=
  push n ++ push node ++ rd iReg ++ push n ++ raw [0x02] ++ add base ++ raw [0x5e]

def forsBody (p : Plan) : Code :=
  let n := p.n
  lab "fors" ++ set iReg 0 ++ set depth p.a ++ lab "ftree" ++
  rd iReg ++ push p.a ++ raw [0x02] ++ dup 1 ++ shr 3 ++ add digest ++ raw [0x51, 0x90] ++
  mask 3 ++ push (256 - p.a) ++ raw [0x03, 0x1c] ++ mask p.a ++
  rd iReg ++ shl p.a ++ raw [0x17] ++ wr ix ++
  address p 3 (push 0) (rd ix) ++ takeSig payload n ++ thCall n "fleaf" ++
  call "fclimb" "froot" ++ saveAt forsTmp n ++
  inc iReg 1 ++ below iReg p.k ++ br "ftree" ++
  address p 4 (push 0) (push 0) ++ copy payload forsTmp (p.k * n) ++
  thCall (p.k * n) "fpk" ++ raw [0x56]

def digit : Code :=
  rd iReg ++ shr 1 ++ add digits ++ raw [0x51] ++ rd iReg ++ mask 1 ++
  shl 2 ++ push 252 ++ raw [0x03, 0x1c] ++ mask 4

def prepare (p : Plan) : Code :=
  let n := p.n
  (if p.plusC then address p 7 (push 0) (push 0) ++ copy payload node n ++
      takeSig (payload + n) 4 ++ thCall (n + 4) "encoded"
   else []) ++
  copy digits node n ++ set iReg 0 ++ set sumReg 0 ++ lab "sum" ++
  digit ++ rd sumReg ++ raw [0x01] ++ wr sumReg ++ inc iReg 1 ++ below iReg (2 * n) ++ br "sum" ++
  (if p.plusC then rd sumReg ++ push 375 ++ raw [0x14, 0x15] ++ br "reject"
   else rd sumReg ++ push (30 * n) ++ raw [0x03] ++ shl 244 ++ wr (digits + n))

def wotsBody (p : Plan) : Code :=
  let n := p.n
  lab "wots" ++ prepare p ++ set iReg 0 ++ lab "chain" ++
  digit ++ wr jReg ++ takeSig node n ++ lab "test" ++ below jReg 15 ++ raw [0x15] ++
  br "endchain" ++ address p 0 (rd iReg) (rd jReg) ++ copy payload node n ++
  thCall n "step" ++ inc jReg 1 ++ go "test" ++ lab "endchain" ++
  saveAt wotsTmp n ++ inc iReg 1 ++ below iReg p.chains ++ br "chain" ++
  address p 1 (push 0) (push 0) ++ copy payload wotsTmp (p.chains * n) ++
  thCall (p.chains * n) "wpk" ++ raw [0x56]

def htBody (p : Plan) : Code :=
  let d := p.hs.length
  lab "ht" ++ lab "xmss" ++
  (if p.plusC then set depth 5 ++ below layer 2 ++ br "lower" ++ set depth 20 ++ lab "lower"
   else set depth p.leafBits) ++
  call "wots" "gotWots" ++ rd leaf ++ wr ix ++ call "xclimb" "gotRoot" ++
  inc layer 1 ++ below layer d ++ raw [0x15] ++ br "top" ++
  (if p.plusC then set depth 5 ++ below layer 2 ++ br "next" ++ set depth 20 ++ lab "next"
   else []) ++
  rd tree ++ push 1 ++ rd depth ++ raw [0x1b] ++ push 1 ++ raw [0x90, 0x03, 0x16] ++ wr leaf ++
  rd tree ++ rd depth ++ raw [0x1c] ++ wr tree ++ go "xmss" ++ lab "top" ++ raw [0x56]

def verifier (v : Profile) : Code :=
  let p := plan v
  start p ++ call "fors" "gotFors" ++ call "ht" "finish" ++
  getBits node p.n ++ push p.n ++ raw [0x35] ++ shr (256 - 8 * p.n) ++
  raw [0x14] ++ retBool ++ lab "reject" ++ push 0 ++ retBool ++
  forsBody p ++ climb p true ++ htBody p ++ wotsBody p ++ climb p false ++
  thBody p ++ (if p.plusC then [] else shake)

end EvmShakeSlhDsa.SlhDsa
