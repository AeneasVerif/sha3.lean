import Sha3.Utils
import Sha3.OfFnWorkaround
import Sha3.Vector

namespace Spec/- {{{ -/

/-
Incremental sponge functions that can be used to initialize a state, absorb the input data
and then incrementally squeeze the required output data.-/

section Sponge/- {{{ -/

def sponge.init : Bitstring (b l) := .replicate (b l) false

def sponge.absorb_inc
  {l: Fin 7}
  (f: Bitstring (b l) → Bitstring (b l))
  (pad: Nat → Nat → Array Bit)
  (r: Nat )
  (N: Array Bit)
  (S_in: Bitstring (b l))
  (r_bnd: 0 < r ∧ r < b l := by omega)
: Bitstring (b l) :=
  let P := N ++ pad r N.size
  /- assert! P.size % r == 0 -/
  let n := P.size / r
  let c := (b l) - r
  let Ps := P.chunks_exact r
  /- assert! Ps.size = n -/
  Id.run do
  let mut S := S_in
  for Pᵢ in Ps do
    S := f (S ^^^ (Pᵢ.setWidth (b l)))
    assert! (Pᵢ.setWidth (b l)) ==
            (Pᵢ ++ Vector.replicate c false).cast (by omega)
  return S

def sponge.squeeze_inc
    (f: Bitstring (b l) → Bitstring (b l))
    (r: Nat)
    (Z: Bitstring m)
    (S: Bitstring (b l))
    (r_bnd: 0 < r ∧ r < b l := by omega)
: Bitstring (b l) × Bitstring d
:=
  if d <= m then
    (S, Z.setWidth d)
  else
    sponge.squeeze_inc f r (Z ++ S.setWidth r) (f S)
termination_by d - m

end Sponge/- }}} -/


-- Incremental API for SHAKE128
def SHAKE128Init : Bitstring (b 6) := sponge.init
def SHAKE128Absorb (ctx : Bitstring (b 6)) (M : Array Bit) : Bitstring (b 6) :=
  sponge.absorb_inc (f := Keccak.P 6 (nᵣ := 24))
                    (pad := «pad10*1»)
                    (r := (b 6) - 256)
                    (N := M ++ SHAKE_suffix)
                    ctx (by decide)
def SHAKE128Squeeze (ctx : Bitstring (b 6)) (z : ℕ) : Bitstring (b 6) × Bitstring z :=
  sponge.squeeze_inc (f := Keccak.P 6 (nᵣ := 24))
                 (r := (b 6) - 256)
                 #v[]
                 ctx (by decide)

def SHAKE128Inc  (M : Array Bit)(d: Nat) : Bitstring d :=
  let S := SHAKE128Init
  let S := SHAKE128Absorb S M
  let (_, out) := SHAKE128Squeeze S d
  out

end Spec/- }}} -/
