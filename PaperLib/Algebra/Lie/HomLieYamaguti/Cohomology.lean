module

public import PaperLib.Algebra.Lie.HomLieYamaguti.Coboundary
import Mathlib.Tactic.Abel

/-!
# Yamaguti Cohomology Modules for Multiplicative Hom-Lie-Yamaguti Algebras

Formalizes the cocycle submodules `cocycles`, coboundary submodules `coboundaries`, Yamaguti
cohomology `R`-modules `cohomology`, degree-`1` cocycles `oneCocycles`, and the embedding of
`(2,3)`-cocycles into `ker(δ)` (`isTwoThreeCocycle_imp_delta_eq_zero`) for a multiplicative
Hom-Lie-Yamaguti algebra `(L : HomLieYamaguti R A)` with coefficients in
`(M : HomLieYamagutiRepresentation L V)`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Algebra.Lie

universe u v w

namespace HomLieYamagutiRepresentation

open LieYamagutiCochain (toOne)

variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {L : HomLieYamaguti R A} [L.IsMultiplicative]

/-- The `R`-submodule of paired `(2n, 2n+1)`-cocycles `Z^{(2n, 2n+1)}(L, M) = ker(δ)`. -/
def cocycles (M : HomLieYamagutiRepresentation L V) (n : ℕ) :
    Submodule R (HomLieYamagutiPairedCochain L M n) := LinearMap.ker (delta M (n := n))

/-- Membership characterization for `cocycles`. -/
@[simp] theorem mem_cocycles_iff (M : HomLieYamagutiRepresentation L V) (n : ℕ)
    (fg : HomLieYamagutiPairedCochain L M n) : fg ∈ cocycles M n ↔ delta M fg = 0 := by rfl

/-- The `R`-submodule of paired `(2n, 2n+1)`-coboundaries `B^{(2n, 2n+1)}(L, M)`. -/
def coboundaries (M : HomLieYamagutiRepresentation L V) :
    (n : ℕ) → Submodule R (HomLieYamagutiPairedCochain L M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (delta M (n := n))

/-- Degree-`0` coboundaries vanish. -/
@[simp] theorem coboundaries_zero (M : HomLieYamagutiRepresentation L V) :
    coboundaries M 0 = ⊥ := by rfl

/-- Degree-`(n+1)` coboundaries equal the range of `delta M (n := n)`. -/
@[simp] theorem coboundaries_succ (M : HomLieYamagutiRepresentation L V) (n : ℕ) :
    coboundaries M (n + 1) = LinearMap.range (delta M (n := n)) := by rfl

/-- Degree-`1` coboundaries equal the range of `deltaOne M`. -/
theorem coboundaries_one (M : HomLieYamagutiRepresentation L V) :
    coboundaries M 1 = LinearMap.range (deltaOne M) := by
  ext x; simp only [coboundaries_succ, LinearMap.mem_range]; constructor
  · rintro ⟨fg, rfl⟩; exact ⟨fg.2, (delta_zero_eq_deltaOne M fg).symm⟩
  · rintro ⟨f, rfl⟩; exact ⟨(0, f), (deltaOne_eq_delta M f).symm⟩

/-- Every coboundary is a cocycle: `B^{(2n, 2n+1)}(L, M) ≤ Z^{(2n, 2n+1)}(L, M)`. -/
theorem coboundaries_le_cocycles (M : HomLieYamagutiRepresentation L V) (n : ℕ) :
    coboundaries M n ≤ cocycles M n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    intro x hx; rcases LinearMap.mem_range.mp hx with ⟨fg, rfl⟩; exact delta_comp_delta M fg

/-- The `(2n, 2n+1)`-Yamaguti cohomology `R`-module
`H^{(2n, 2n+1)}(L, M) = Z^{(2n, 2n+1)}(L, M) / B^{(2n, 2n+1)}(L, M)`. -/
def cohomology (M : HomLieYamagutiRepresentation L V) (n : ℕ) : Type _ :=
  (cocycles M n) ⧸ ((coboundaries M n).comap (cocycles M n).subtype)

/-- `AddCommGroup` structure on `cohomology M n`. -/
instance instAddCommGroupCohomology (M : HomLieYamagutiRepresentation L V) (n : ℕ) :
    AddCommGroup (cohomology M n) :=
  inferInstanceAs (AddCommGroup ((cocycles M n) ⧸
    ((coboundaries M n).comap (cocycles M n).subtype)))

/-- `Module R` structure on `cohomology M n`. -/
instance instModuleCohomology (M : HomLieYamagutiRepresentation L V) (n : ℕ) :
    Module R (cohomology M n) :=
  inferInstanceAs (Module R ((cocycles M n) ⧸ ((coboundaries M n).comap (cocycles M n).subtype)))

/-- The `R`-submodule of `1`-cocycles `Z¹(L, M) = ker(δ₁)`. -/
def oneCocycles (M : HomLieYamagutiRepresentation L V) :
    Submodule R (HomLieYamagutiCochain L M 1) := LinearMap.ker (deltaOne M)

/-- Pointwise characterization of `1`-cocycles in terms of `δ_I = 0` and `δ_II = 0`. -/
theorem mem_oneCocycles_iff (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) :
    f ∈ oneCocycles M ↔
      (∀ x y : A, M.rho x (toOne f.1 y) - M.rho y (toOne f.1 x) - toOne f.1 (L.bracket x y) = 0) ∧
      (∀ x y z : A, M.dOp x y (toOne f.1 z) + M.theta y z (toOne f.1 x) -
          M.theta x z (toOne f.1 y) - toOne f.1 (L.ternary x y z) = 0) := by
  simp only [oneCocycles, LinearMap.mem_ker, Prod.ext_iff, deltaOne_fst, deltaOne_snd]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa using DFunLike.congr_fun (congrArg Subtype.val h1) (fun i ↦ if i.val = 0 then x else y)
  · simpa using DFunLike.congr_fun (congrArg Subtype.val h2)
      (fun i ↦ if i.val = 0 then x else if i.val = 1 then y else z)
  · exact HomLieYamagutiCochain.ext fun x ↦ by simpa using h1 (x 0) (x 1)
  · exact HomLieYamagutiCochain.ext fun x ↦ by simpa using h2 (x 0) (x 1) (x 2)

/-- Every `(2,3)`-cocycle `(F, G)` of `L` with values in `M` induces a paired `(2,3)`-cochain
`(f, g) : HomLieYamagutiPairedCochain L M 1` satisfying `δ(f, g) = 0`. -/
theorem isTwoThreeCocycle_imp_delta_eq_zero (M : HomLieYamagutiRepresentation L V)
    {F : A →ₗ[R] A →ₗ[R] V} {G : A →ₗ[R] A →ₗ[R] A →ₗ[R] V}
    (hFG : L.IsTwoThreeCocycle M F G) :
    let h := (HomLieYamaguti.isTwoThreeCocycle_iff L M F G).mp hFG
    let f : HomLieYamagutiCochain L M 2 := HomLieYamagutiCochain.ofTwo M F h.1 h.2.2.1
    let g : HomLieYamagutiCochain L M 3 := HomLieYamagutiCochain.ofThree M G h.2.1 h.2.2.2.1
    delta M (n := 1) (f, g) = 0 := by
  intro h f g
  have htw : L.twist ^ 2 = L.twist ∘ₗ L.twist := by rw [sq]; rfl
  have hf_eval : ∀ a b : A, f.1 ![a, b] = F a b := fun a b ↦ by
    simpa only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      HomLieYamagutiCochain.ofTwo_apply M F h.1 h.2.2.1 ![a, b]
  have hg_eval : ∀ a b c : A, g.1 ![a, b, c] = G a b c := fun a b c ↦ by
    simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      HomLieYamagutiCochain.ofThree_apply M G h.2.1 h.2.2.2.1 ![a, b, c]
  have h1 : deltaI M (n := 1) (f, g) = 0 := by
    apply HomLieYamagutiCochain.ext; intro x
    have hx : x = ![x 0, x 1, x 2, x 3] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, deltaI_one_apply]
    have h4 := h.2.2.2.2.2.2.1 (x 0) (x 1) (x 2) (x 3)
    simp only [← htw] at h4
    simp only [hf_eval, hg_eval, Submodule.coe_zero, LieYamagutiCochain.zero_apply]
    rw [eq_sub_of_add_eq h4]; abel
  have h2 : deltaII M (n := 1) g = 0 := by
    apply HomLieYamagutiCochain.ext; intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, deltaII_one_apply]
    have h5 := h.2.2.2.2.2.2.2 (x 0) (x 1) (x 2) (x 3) (x 4)
    simp only [← htw] at h5
    simp only [hg_eval, Submodule.coe_zero, LieYamagutiCochain.zero_apply]
    rw [eq_sub_of_add_eq h5]; abel
  exact Prod.ext (by rw [delta_fst]; exact h1) (by rw [delta_snd]; exact h2)

end HomLieYamagutiRepresentation

end PaperLib.Algebra.Lie
