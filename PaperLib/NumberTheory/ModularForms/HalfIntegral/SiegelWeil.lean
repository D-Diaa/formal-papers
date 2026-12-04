module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.Eisenstein

/-!
# Congruence Arithmetic Helper for Half-Integral Modular Forms

Elementary residue-class helper for half-integral weight modular forms and level-$4N$ congruence
arithmetic.

## Main declarations

- `PaperLib.HalfIntegralModular.isUnit_intCast_zmod_of_isCoprime`: an integer coprime to `M` casts
  to a unit in `ZMod M`.
-/

public section

open UpperHalfPlane

namespace PaperLib.HalfIntegralModular

/-- An integer coprime to `M` casts to a unit in `ZMod M`. -/
lemma isUnit_intCast_zmod_of_isCoprime {M : ℕ} {k : ℤ} (hk : IsCoprime k M) :
    IsUnit ((k : ℤ) : ZMod M) := by
  obtain ⟨a, b, hab⟩ := hk
  refine isUnit_iff_exists_inv.mpr ⟨((a : ℤ) : ZMod M), ?_⟩
  have hcast : ((a * k + b * (M : ℤ) : ℤ) : ZMod M) = 1 := by
    rw [hab, Int.cast_one]
  simpa [mul_comm, ZMod.natCast_self] using hcast

end PaperLib.HalfIntegralModular
