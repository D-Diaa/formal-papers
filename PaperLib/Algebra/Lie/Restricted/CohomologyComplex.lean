module

public import PaperLib.Algebra.Lie.Restricted.Basic
public import PaperLib.Algebra.Lie.Restricted.Cohomology
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Low-Degree Odd-Characteristic Restricted Lie Cohomology Complex

Restricted Chevalley--Eilenberg cochain complex up to degree `3` and restricted cohomology groups
`firstCohomology` (`H^1_*`) and `secondCohomology` (`H^2_*`) over a commutative ring `R` of prime
characteristic `p` (principally odd `p > 2`), built on the Evans--Fuchs obstruction predicates and
induced compatibility theorems in `PaperLib.Algebra.Lie.Restricted.Cohomology`.

## Main declarations

* `CochainTwo`, `CochainThree`: restricted `2`- and `3`-cochain modules (`HasStarProp` and
  `HasDoubleStarProp`).
* `dStar0`, `dStar1`, `dStar2`: restricted differentials up to degree `2`, satisfying
  `dStar1_dStar0` and `dStar2_dStar1`.
* `cocycleOne`, `coboundaryOne`, `firstCohomology`, `cocycleTwo`, `coboundaryTwo`,
  `secondCohomology`: restricted low-degree cocycles, coboundaries, and cohomology quotients.
* `gl2_p3_cochain_witness`, `doubleStarDiff_omit_zero_trivial_counterexample`: non-vacuity and
  sharpness witnesses at `p = 3`.
-/

public section

universe u v w

namespace RestrictedLieAlgebra.Cohomology

/-! ### Private Helpers -/

section Helpers

private lemma altTwo_swap {R : Type u} {L : Type v} {M : Type w} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup M] [Module R M] (φ : L [⋀^Fin 2]→ₗ[R] M) (a b : L) :
    φ ![a, b] = -φ ![b, a] :=
  eq_neg_of_add_eq_zero_right <| by
    simpa [show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] by ext i; fin_cases i <;> rfl]
      using φ.map_swap_add ![a, b] (i := 0) (j := 1) (by decide)

end Helpers

/-! ### Section 1: Restricted Cochain Complex and Low-Degree Cohomology -/

section RestrictedComplex

/-- Restricted `2`-cochains `C^2_*(L, M)` satisfying `HasStarProp`. -/
@[ext] structure CochainTwo (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] where
  /-- Underlying alternating `2`-cochain. -/
  phi : L [⋀^Fin 2]→ₗ[R] M
  /-- Accompanying map `L → M` on the `p`-map component. -/
  omega : L → M
  /-- Proof that `(phi, omega)` satisfies the `(*)`-property. -/
  hasStar : HasStarProp R p L M phi omega

namespace CochainTwo

section Base

variable {R : Type u} {p : ℕ} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

@[simp] theorem omega_smul (c : CochainTwo R p L M) (r : R) (x : L) :
    c.omega (r • x) = r ^ p • c.omega x := ((hasStarProp_iff _ _).mp c.hasStar).1 r x

@[simp] theorem omega_add (c : CochainTwo R p L M) (x y : L) :
    c.omega (x + y) = c.omega x + c.omega y + starDiff R p L M c.phi x y :=
  ((hasStarProp_iff _ _).mp c.hasStar).2 x y

theorem omega_zero (hp : 0 < p) (c : CochainTwo R p L M) : c.omega 0 = 0 := by
  have h := c.omega_smul 0 0; rwa [zero_smul, zero_pow hp.ne', zero_smul] at h

end Base

section Algebra

variable {R : Type u} {p : ℕ} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

instance instAddCommGroup : AddCommGroup (CochainTwo R p L M) :=
  let _ : Zero (CochainTwo R p L M) := ⟨⟨0, 0, hasStarProp_zero⟩⟩
  let _ : Add (CochainTwo R p L M) :=
    ⟨fun a b ↦ ⟨a.phi + b.phi, a.omega + b.omega, a.hasStar.add b.hasStar⟩⟩
  let _ : Neg (CochainTwo R p L M) := ⟨fun a ↦ ⟨-a.phi, -a.omega, a.hasStar.neg⟩⟩
  let _ : Sub (CochainTwo R p L M) :=
    ⟨fun a b ↦ ⟨a.phi - b.phi, a.omega - b.omega, a.hasStar.sub b.hasStar⟩⟩
  let _ : SMul ℕ (CochainTwo R p L M) := ⟨fun n a ↦ ⟨n • a.phi, fun x ↦ n • a.omega x, by
    convert a.hasStar.smul (n : R) using 1 <;> ext <;> simp [Nat.cast_smul_eq_nsmul]⟩⟩
  let _ : SMul ℤ (CochainTwo R p L M) := ⟨fun k a ↦ ⟨k • a.phi, fun x ↦ k • a.omega x, by
    convert a.hasStar.smul (k : R) using 1 <;> ext <;> simp [Int.cast_smul_eq_zsmul]⟩⟩
  Function.Injective.addCommGroup (fun c : CochainTwo R p L M ↦ (c.phi, c.omega))
    (fun _ _ h ↦ CochainTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (CochainTwo R p L M) :=
  let _ : SMul R (CochainTwo R p L M) := ⟨fun r c ↦ ⟨r • c.phi, r • c.omega, c.hasStar.smul r⟩⟩
  Function.Injective.module R
    { toFun := fun c : CochainTwo R p L M ↦ (c.phi, c.omega)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CochainTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

section

variable (R p L M)

/-- Projection from `CochainTwo R p L M` onto the underlying alternating `2`-cochain. -/
def phiHom : CochainTwo R p L M →ₗ[R] L [⋀^Fin 2]→ₗ[R] M where
  toFun c := c.phi; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem phiHom_def : phiHom R p L M = ⟨⟨CochainTwo.phi, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := by rfl

end

@[simp] theorem coe_phi (c : CochainTwo R p L M) : phiHom R p L M c = c.phi := by rfl

@[simp] theorem zero_phi : (0 : CochainTwo R p L M).phi = 0 := by rfl

@[simp] theorem add_phi (a b : CochainTwo R p L M) : (a + b).phi = a.phi + b.phi := by rfl

@[simp] theorem neg_phi (c : CochainTwo R p L M) : (-c).phi = -c.phi := by rfl

@[simp] theorem sub_phi (a b : CochainTwo R p L M) : (a - b).phi = a.phi - b.phi := by rfl

@[simp] theorem smul_phi (r : R) (c : CochainTwo R p L M) : (r • c).phi = r • c.phi := by rfl

@[simp] theorem zero_omega (x : L) : (0 : CochainTwo R p L M).omega x = 0 := by rfl

@[simp] theorem add_omega (a b : CochainTwo R p L M) (x : L) :
    (a + b).omega x = a.omega x + b.omega x := by rfl

@[simp] theorem neg_omega (c : CochainTwo R p L M) (x : L) : (-c).omega x = -c.omega x := by rfl

@[simp] theorem sub_omega (a b : CochainTwo R p L M) (x : L) :
    (a - b).omega x = a.omega x - b.omega x := by rfl

@[simp] theorem smul_omega (r : R) (c : CochainTwo R p L M) (x : L) :
    (r • c).omega x = r • c.omega x := by rfl

end Algebra

end CochainTwo

/-- Restricted `3`-cochains `C^3_*(L, M)` satisfying `HasDoubleStarProp`. -/
@[ext] structure CochainThree (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] where
  /-- Underlying alternating `3`-cochain. -/
  alpha : L [⋀^Fin 3]→ₗ[R] M
  /-- Accompanying bilinear-in-first-variable map `L →ₗ[R] L → M`. -/
  beta : L →ₗ[R] L → M
  /-- Proof that `(alpha, beta)` satisfies the `(**)`-property. -/
  hasDoubleStar : HasDoubleStarProp R p L M alpha beta

namespace CochainThree

section Base

variable {R : Type u} {p : ℕ} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

@[simp] theorem beta_smul (c : CochainThree R p L M) (r : R) (x y : L) :
    c.beta x (r • y) = r ^ p • c.beta x y :=
  ((hasDoubleStarProp_iff _ _).mp c.hasDoubleStar).1 r x y

@[simp] theorem beta_add (c : CochainThree R p L M) (x y₁ y₂ : L) :
    c.beta x (y₁ + y₂) = c.beta x y₁ + c.beta x y₂ - doubleStarDiff R p L M c.alpha x y₁ y₂ :=
  ((hasDoubleStarProp_iff _ _).mp c.hasDoubleStar).2 x y₁ y₂

theorem beta_zero_right (hp : 0 < p) (c : CochainThree R p L M) (x : L) : c.beta x 0 = 0 := by
  have h := c.beta_smul 0 x 0; rwa [zero_smul, zero_pow hp.ne', zero_smul] at h

end Base

section Algebra

variable {R : Type u} {p : ℕ} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

instance instAddCommGroup : AddCommGroup (CochainThree R p L M) :=
  let _ : Zero (CochainThree R p L M) := ⟨⟨0, 0, hasDoubleStarProp_zero⟩⟩
  let _ : Add (CochainThree R p L M) :=
    ⟨fun a b ↦ ⟨a.alpha + b.alpha, a.beta + b.beta, a.hasDoubleStar.add b.hasDoubleStar⟩⟩
  let _ : Neg (CochainThree R p L M) := ⟨fun a ↦ ⟨-a.alpha, -a.beta, a.hasDoubleStar.neg⟩⟩
  let _ : Sub (CochainThree R p L M) :=
    ⟨fun a b ↦ ⟨a.alpha - b.alpha, a.beta - b.beta, a.hasDoubleStar.sub b.hasDoubleStar⟩⟩
  let _ : SMul ℕ (CochainThree R p L M) := ⟨fun n a ↦ ⟨n • a.alpha, n • a.beta, by
    convert a.hasDoubleStar.smul (n : R) using 1 <;> ext <;> simp [Nat.cast_smul_eq_nsmul]⟩⟩
  let _ : SMul ℤ (CochainThree R p L M) := ⟨fun k a ↦ ⟨k • a.alpha, k • a.beta, by
    convert a.hasDoubleStar.smul (k : R) using 1 <;> ext <;> simp [Int.cast_smul_eq_zsmul]⟩⟩
  Function.Injective.addCommGroup (fun c : CochainThree R p L M ↦ (c.alpha, c.beta))
    (fun _ _ h ↦ CochainThree.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (CochainThree R p L M) :=
  let _ : SMul R (CochainThree R p L M) :=
    ⟨fun r c ↦ ⟨r • c.alpha, r • c.beta, c.hasDoubleStar.smul r⟩⟩
  Function.Injective.module R
    { toFun := fun c : CochainThree R p L M ↦ (c.alpha, c.beta)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CochainThree.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

section

variable (R p L M)

/-- Projection from `CochainThree R p L M` onto the underlying alternating `3`-cochain. -/
def alphaHom : CochainThree R p L M →ₗ[R] L [⋀^Fin 3]→ₗ[R] M where
  toFun c := c.alpha; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem alphaHom_def :
    alphaHom R p L M = ⟨⟨CochainThree.alpha, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := by rfl

end

@[simp] theorem coe_alpha (c : CochainThree R p L M) : alphaHom R p L M c = c.alpha := by rfl

@[simp] theorem zero_alpha : (0 : CochainThree R p L M).alpha = 0 := by rfl

@[simp] theorem add_alpha (a b : CochainThree R p L M) :
    (a + b).alpha = a.alpha + b.alpha := by rfl

@[simp] theorem neg_alpha (c : CochainThree R p L M) : (-c).alpha = -c.alpha := by rfl

@[simp] theorem sub_alpha (a b : CochainThree R p L M) :
    (a - b).alpha = a.alpha - b.alpha := by rfl

@[simp] theorem smul_alpha (r : R) (c : CochainThree R p L M) :
    (r • c).alpha = r • c.alpha := by rfl

@[simp] theorem zero_beta (x y : L) : (0 : CochainThree R p L M).beta x y = 0 := by rfl

@[simp] theorem add_beta (a b : CochainThree R p L M) (x y : L) :
    (a + b).beta x y = a.beta x y + b.beta x y := by rfl

@[simp] theorem neg_beta (c : CochainThree R p L M) (x y : L) :
    (-c).beta x y = -c.beta x y := by rfl

@[simp] theorem sub_beta (a b : CochainThree R p L M) (x y : L) :
    (a - b).beta x y = a.beta x y - b.beta x y := by rfl

@[simp] theorem smul_beta (r : R) (c : CochainThree R p L M) (x y : L) :
    (r • c).beta x y = r • c.beta x y := by rfl

end Algebra

end CochainThree

section DifferentialsAndCohomology

variable (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The degree-`0` restricted differential `d_*^0 : C^0_*(L, M) →ₗ[R] C^1_*(L, M)`. -/
def dStar0 : (L [⋀^Fin 0]→ₗ[R] M) →ₗ[R] (L [⋀^Fin 1]→ₗ[R] M) := ceDiff R L M 0

variable {R L M} in theorem dStar0_def : dStar0 R L M = ceDiff R L M 0 := by rfl

variable {R L M} in
@[simp] theorem dStar0_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    dStar0 R L M ω v = -⁅v 0, ω ![]⁆ := ceDiff_zero_apply ω v

section

variable [CharP R p] [Fact p.Prime] [RestrictedLieAlgebra R p L]

/-- The degree-`2` restricted differential `d_*^2 : C^2_*(L, M) →ₗ[R] C^3_*(L, M)`. -/
def dStar2 (hp : 2 < p) : CochainTwo R p L M →ₗ[R] CochainThree R p L M where
  toFun c := ⟨ceDiff R L M 2 c.phi, indTwo R p L M c.phi c.omega,
    hasDoubleStarProp_ceDiff_indTwo hp c.hasStar⟩
  map_add' _ _ := CochainThree.ext (map_add _ _ _) (indTwo_add _ _ _ _)
  map_smul' _ _ := CochainThree.ext (map_smul _ _ _) (indTwo_smul _ _ _)

variable {R p L M} in
theorem dStar2_def (hp : 2 < p) (c : CochainTwo R p L M) :
    dStar2 R p L M hp c = ⟨ceDiff R L M 2 c.phi, indTwo R p L M c.phi c.omega,
      hasDoubleStarProp_ceDiff_indTwo hp c.hasStar⟩ := by rfl

variable {R p L M} in
@[simp] theorem dStar2_alpha (hp : 2 < p) (c : CochainTwo R p L M) :
    (dStar2 R p L M hp c).alpha = ceDiff R L M 2 c.phi := by rfl

variable {R p L M} in
@[simp] theorem dStar2_beta (hp : 2 < p) (c : CochainTwo R p L M) :
    (dStar2 R p L M hp c).beta = indTwo R p L M c.phi c.omega := by rfl

/-- Restricted `2`-cocycles `Z^2_*(L, M) = ker d_*^2`. -/
def cocycleTwo (hp : 2 < p) : Submodule R (CochainTwo R p L M) := LinearMap.ker (dStar2 R p L M hp)

theorem cocycleTwo_def (hp : 2 < p) :
    cocycleTwo R p L M hp = LinearMap.ker (dStar2 R p L M hp) := by rfl

theorem mem_cocycleTwo_iff (hp : 2 < p) {c : CochainTwo R p L M} :
    c ∈ cocycleTwo R p L M hp ↔ ceDiff R L M 2 c.phi = 0 ∧ indTwo R p L M c.phi c.omega = 0 := by
  simp only [cocycleTwo, LinearMap.mem_ker, CochainThree.ext_iff, dStar2_alpha, dStar2_beta,
    CochainThree.zero_alpha]; rfl

section

variable [IsRestrictedLieModule R p L M]

/-- The degree-`1` restricted differential `d_*^1 : C^1_*(L, M) →ₗ[R] C^2_*(L, M)`. -/
def dStar1 : (L [⋀^Fin 1]→ₗ[R] M) →ₗ[R] CochainTwo R p L M where
  toFun f := ⟨ceDiff R L M 1 f, indOne R p L M f, hasStarProp_ceDiff_indOne f⟩
  map_add' _ _ := CochainTwo.ext (map_add _ _ _) (funext fun x ↦ indOne_add _ _ x)
  map_smul' _ _ := CochainTwo.ext (map_smul _ _ _) (funext fun x ↦ indOne_smul _ _ x)

variable {R p L M} in
theorem dStar1_def (f : L [⋀^Fin 1]→ₗ[R] M) :
    dStar1 R p L M f = ⟨ceDiff R L M 1 f, indOne R p L M f, hasStarProp_ceDiff_indOne f⟩ := by rfl

variable {R p L M} in
@[simp] theorem dStar1_phi (f : L [⋀^Fin 1]→ₗ[R] M) :
    (dStar1 R p L M f).phi = ceDiff R L M 1 f := by rfl

variable {R p L M} in
@[simp] theorem dStar1_omega (f : L [⋀^Fin 1]→ₗ[R] M) :
    (dStar1 R p L M f).omega = indOne R p L M f := by rfl

@[simp] theorem dStar1_dStar0 (ω : L [⋀^Fin 0]→ₗ[R] M) : dStar1 R p L M (dStar0 R L M ω) = 0 :=
  CochainTwo.ext (ceDiff_ceDiff 0 ω) (funext (indOne_ceDiff_zero ω))

theorem dStar1_comp_dStar0 : (dStar1 R p L M).comp (dStar0 R L M) = 0 :=
  LinearMap.ext (dStar1_dStar0 R p L M)

@[simp] theorem dStar2_dStar1 (hp : 2 < p) (f : L [⋀^Fin 1]→ₗ[R] M) :
    dStar2 R p L M hp (dStar1 R p L M f) = 0 := CochainThree.ext (ceDiff_ceDiff 1 f)
  (LinearMap.ext fun x ↦ funext fun y ↦ indTwo_ceDiff_indOne f x y)

theorem dStar2_comp_dStar1 (hp : 2 < p) : (dStar2 R p L M hp).comp (dStar1 R p L M) = 0 :=
  LinearMap.ext (dStar2_dStar1 R p L M hp)

/-- Restricted `1`-cocycles `Z^1_*(L, M) = ker d_*^1`. -/
def cocycleOne : Submodule R (L [⋀^Fin 1]→ₗ[R] M) := LinearMap.ker (dStar1 R p L M)

theorem cocycleOne_def : cocycleOne R p L M = LinearMap.ker (dStar1 R p L M) := by rfl

theorem mem_cocycleOne_iff {f : L [⋀^Fin 1]→ₗ[R] M} :
    f ∈ cocycleOne R p L M ↔ ceDiff R L M 1 f = 0 ∧ indOne R p L M f = 0 := by
  simp only [cocycleOne, LinearMap.mem_ker, CochainTwo.ext_iff, dStar1_phi, dStar1_omega,
    CochainTwo.zero_phi]; rfl

/-- Corestriction of `d_*^0` to restricted `1`-cocycles. -/
def dStar0Cocycle : (L [⋀^Fin 0]→ₗ[R] M) →ₗ[R] cocycleOne R p L M :=
  (dStar0 R L M).codRestrict (cocycleOne R p L M) (dStar1_dStar0 R p L M)

@[simp] theorem dStar0Cocycle_coe (ω : L [⋀^Fin 0]→ₗ[R] M) :
    (dStar0Cocycle R p L M ω : L [⋀^Fin 1]→ₗ[R] M) = dStar0 R L M ω := by rfl

/-- Restricted `1`-coboundaries `B^1_*(L, M) ⊆ Z^1_*(L, M)`. -/
def coboundaryOne : Submodule R (cocycleOne R p L M) := LinearMap.range (dStar0Cocycle R p L M)

theorem coboundaryOne_def :
    coboundaryOne R p L M = LinearMap.range (dStar0Cocycle R p L M) := by rfl

theorem mem_coboundaryOne_iff {f : cocycleOne R p L M} :
    f ∈ coboundaryOne R p L M ↔ ∃ ω : L [⋀^Fin 0]→ₗ[R] M, dStar0Cocycle R p L M ω = f :=
  LinearMap.mem_range

/-- First restricted Lie algebra cohomology `H^1_*(L, M) = Z^1_*(L, M) / B^1_*(L, M)`. -/
abbrev firstCohomology : Type (max v w) := cocycleOne R p L M ⧸ coboundaryOne R p L M

/-- Quotient map `Z^1_*(L, M) → H^1_*(L, M)`. -/
def firstCohomologyMk : cocycleOne R p L M →ₗ[R] firstCohomology R p L M :=
  (coboundaryOne R p L M).mkQ

theorem firstCohomologyMk_eq_zero_iff (f : cocycleOne R p L M) :
    firstCohomologyMk R p L M f = 0 ↔ ∃ ω : L [⋀^Fin 0]→ₗ[R] M, dStar0Cocycle R p L M ω = f := by
  rw [firstCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_coboundaryOne_iff]

theorem firstCohomologyMk_surjective : Function.Surjective (firstCohomologyMk R p L M) :=
  Submodule.Quotient.mk_surjective _

/-- Universal descent of linear maps vanishing on `B^1_*(L, M)` to `H^1_*(L, M)`. -/
def firstCohomologyLift {N : Type*} [AddCommGroup N] [Module R N]
    (g : cocycleOne R p L M →ₗ[R] N) (hg : ∀ ω, g (dStar0Cocycle R p L M ω) = 0) :
    firstCohomology R p L M →ₗ[R] N := (coboundaryOne R p L M).liftQ g fun _ h ↦ by
  obtain ⟨ω, rfl⟩ := (mem_coboundaryOne_iff R p L M).mp h; exact hg ω

@[simp] theorem firstCohomologyLift_mk {N : Type*} [AddCommGroup N] [Module R N]
    (g : cocycleOne R p L M →ₗ[R] N) (hg : ∀ ω, g (dStar0Cocycle R p L M ω) = 0)
    (f : cocycleOne R p L M) :
    firstCohomologyLift R p L M g hg (firstCohomologyMk R p L M f) = g f := by rfl

theorem firstCohomologyLift_unique {N : Type*} [AddCommGroup N] [Module R N]
    (g : cocycleOne R p L M →ₗ[R] N) (hg : ∀ ω, g (dStar0Cocycle R p L M ω) = 0)
    (h : firstCohomology R p L M →ₗ[R] N) (hh : h.comp (firstCohomologyMk R p L M) = g) :
    h = firstCohomologyLift R p L M g hg := LinearMap.ext fun x ↦ by
  obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R p L M x
  exact (LinearMap.congr_fun hh f).trans (firstCohomologyLift_mk R p L M g hg f).symm

/-- Corestriction of `d_*^1` to restricted `2`-cocycles. -/
def dStar1Cocycle (hp : 2 < p) : (L [⋀^Fin 1]→ₗ[R] M) →ₗ[R] cocycleTwo R p L M hp :=
  (dStar1 R p L M).codRestrict (cocycleTwo R p L M hp) (dStar2_dStar1 R p L M hp)

@[simp] theorem dStar1Cocycle_coe (hp : 2 < p) (f : L [⋀^Fin 1]→ₗ[R] M) :
    (dStar1Cocycle R p L M hp f : CochainTwo R p L M) = dStar1 R p L M f := by rfl

/-- Restricted `2`-coboundaries `B^2_*(L, M) ⊆ Z^2_*(L, M)`. -/
def coboundaryTwo (hp : 2 < p) : Submodule R (cocycleTwo R p L M hp) :=
  LinearMap.range (dStar1Cocycle R p L M hp)

theorem coboundaryTwo_def (hp : 2 < p) :
    coboundaryTwo R p L M hp = LinearMap.range (dStar1Cocycle R p L M hp) := by rfl

theorem mem_coboundaryTwo_iff (hp : 2 < p) {c : cocycleTwo R p L M hp} :
    c ∈ coboundaryTwo R p L M hp ↔ ∃ f : L [⋀^Fin 1]→ₗ[R] M, dStar1Cocycle R p L M hp f = c :=
  LinearMap.mem_range

/-- Second restricted Lie algebra cohomology `H^2_*(L, M) = Z^2_*(L, M) / B^2_*(L, M)`. -/
abbrev secondCohomology (hp : 2 < p) : Type (max v w) :=
  cocycleTwo R p L M hp ⧸ coboundaryTwo R p L M hp

/-- Quotient map `Z^2_*(L, M) → H^2_*(L, M)`. -/
def secondCohomologyMk (hp : 2 < p) : cocycleTwo R p L M hp →ₗ[R] secondCohomology R p L M hp :=
  (coboundaryTwo R p L M hp).mkQ

theorem secondCohomologyMk_eq_zero_iff (hp : 2 < p) (c : cocycleTwo R p L M hp) :
    secondCohomologyMk R p L M hp c = 0 ↔
      ∃ f : L [⋀^Fin 1]→ₗ[R] M, dStar1Cocycle R p L M hp f = c := by
  rw [secondCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_coboundaryTwo_iff]

theorem secondCohomologyMk_surjective (hp : 2 < p) :
    Function.Surjective (secondCohomologyMk R p L M hp) := Submodule.Quotient.mk_surjective _

/-- Universal descent of linear maps vanishing on `B^2_*(L, M)` to `H^2_*(L, M)`. -/
def secondCohomologyLift {N : Type*} [AddCommGroup N] [Module R N] (hp : 2 < p)
    (g : cocycleTwo R p L M hp →ₗ[R] N) (hg : ∀ f, g (dStar1Cocycle R p L M hp f) = 0) :
    secondCohomology R p L M hp →ₗ[R] N := (coboundaryTwo R p L M hp).liftQ g fun _ h ↦ by
  obtain ⟨f, rfl⟩ := (mem_coboundaryTwo_iff R p L M hp).mp h; exact hg f

@[simp] theorem secondCohomologyLift_mk {N : Type*} [AddCommGroup N] [Module R N] (hp : 2 < p)
    (g : cocycleTwo R p L M hp →ₗ[R] N) (hg : ∀ f, g (dStar1Cocycle R p L M hp f) = 0)
    (c : cocycleTwo R p L M hp) :
    secondCohomologyLift R p L M hp g hg (secondCohomologyMk R p L M hp c) = g c := by rfl

theorem secondCohomologyLift_unique {N : Type*} [AddCommGroup N] [Module R N] (hp : 2 < p)
    (g : cocycleTwo R p L M hp →ₗ[R] N) (hg : ∀ f, g (dStar1Cocycle R p L M hp f) = 0)
    (h : secondCohomology R p L M hp →ₗ[R] N)
    (hh : h.comp (secondCohomologyMk R p L M hp) = g) :
    h = secondCohomologyLift R p L M hp g hg := LinearMap.ext fun x ↦ by
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective R p L M hp x
  exact (LinearMap.congr_fun hh c).trans (secondCohomologyLift_mk R p L M hp g hg c).symm

end

end

end DifferentialsAndCohomology

end RestrictedComplex

/-! ### Section 2: Non-Vacuity and Sharpness Witnesses at `p = 3` -/

section Witnesses

private abbrev gl2End := Module.End (ZMod 3) (ZMod 3 × ZMod 3)

private def gl2Mat (a b c d : ZMod 3) : gl2End where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  map_add' _ _ := Prod.ext
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' _ _ := Prod.ext
    (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private def gl2Det3 {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] (m₀ : M) :
    gl2End [⋀^Fin 3]→ₗ[ZMod 3] M where
  toFun v := let ℓ₀ := fun A : gl2End ↦ (A (1, 0)).1
    let ℓ₁ := fun A : gl2End ↦ (A (1, 0)).2; let ℓ₂ := fun A : gl2End ↦ (A (0, 1)).2
    (ℓ₀ (v 0) * (ℓ₁ (v 1) * ℓ₂ (v 2) - ℓ₂ (v 1) * ℓ₁ (v 2)) -
      ℓ₁ (v 0) * (ℓ₀ (v 1) * ℓ₂ (v 2) - ℓ₂ (v 1) * ℓ₀ (v 2)) +
      ℓ₂ (v 0) * (ℓ₀ (v 1) * ℓ₁ (v 2) - ℓ₁ (v 1) * ℓ₀ (v 2))) • m₀
  map_update_add' v i _ _ := by fin_cases i <;> simp [Fin.ext_iff, ← add_smul] <;> congr 1 <;> ring
  map_update_smul' v i _ _ := by fin_cases i <;> simp [Fin.ext_iff, smul_smul] <;> congr 1 <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hij hne ⊢ <;>
      first | exact absurd rfl hne | (rw [← zero_smul (ZMod 3) m₀]; congr 1; rw [hij]; ring)

private lemma gl2_bracket_e12_e21 :
    let _ := LieRing.ofAssociativeRing (A := gl2End)
    ⁅gl2Mat 0 1 0 0, gl2Mat 0 0 1 0⁆ = gl2Mat 1 0 0 0 - gl2Mat 0 0 0 1 :=
  LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext
    (by simp [Ring.lie_def, LinearMap.sub_apply, gl2Mat])
    (by simp [Ring.lie_def, LinearMap.sub_apply, gl2Mat])

/-- Non-vacuity witness on `gl₂(ZMod 3)` (`p = 3`) in the adjoint module. -/
theorem gl2_p3_cochain_witness :
    let L := Module.End (ZMod 3) (ZMod 3 × ZMod 3)
    let _ := LieRing.ofAssociativeRing (A := L)
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ := RestrictedLieAlgebra.ofAssociative (ZMod 3) 3 L
    ∃ f : L [⋀^Fin 1]→ₗ[ZMod 3] L, ∃ x y z : L,
      dStar2 (ZMod 3) 3 L L (by decide) (dStar1 (ZMod 3) 3 L L f) = 0 ∧
        starDiff (ZMod 3) 3 L L (ceDiff (ZMod 3) L L 1 f) x y ≠ 0 ∧
        ∃ α : L [⋀^Fin 3]→ₗ[ZMod 3] L, doubleStarDiff (ZMod 3) 3 L L α x y z ≠ 0 := by
  let _ := LieRing.ofAssociativeRing (A := gl2End)
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ := RestrictedLieAlgebra.ofAssociative (ZMod 3) 3 gl2End
  let e₁₁ := gl2Mat 1 0 0 0; let e₁₂ := gl2Mat 0 1 0 0
  let e₂₁ := gl2Mat 0 0 1 0; let e₂₂ := gl2Mat 0 0 0 1
  let f : gl2End [⋀^Fin 1]→ₗ[ZMod 3] gl2End :=
    { toFun v := ((v 0) (1, 0)).1 • e₁₁
      map_update_add' v i _ _ := by rw [Fin.eq_zero i]; simp [add_smul]
      map_update_smul' v i _ _ := by rw [Fin.eq_zero i]; simp [smul_smul]
      map_eq_zero_of_eq' _ i j _ hne := absurd (Subsingleton.elim i j) hne }
  let α : gl2End [⋀^Fin 3]→ₗ[ZMod 3] gl2End := gl2Det3 e₁₁
  have hb₁₂ : ⁅e₁₁, e₁₂⁆ = e₁₂ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext
    (by simp [Ring.lie_def, e₁₁, e₁₂, gl2Mat])
    (by simp [Ring.lie_def, e₁₁, e₁₂, gl2Mat])
  have hstar :
      starDiff (ZMod 3) 3 gl2End gl2End (ceDiff (ZMod 3) gl2End gl2End 1 f) e₁₁ e₁₂ ≠ 0 := by
    rw [starDiff_three]
    have hf_sq : (ceDiff (ZMod 3) gl2End gl2End 1 f) ![e₁₁, e₁₂] = -e₁₂ := by
      rw [ceDiff_one_apply, show f ![e₁₂] = 0 by simp [f, e₁₂, gl2Mat],
        show f ![e₁₁] = e₁₁ by simp [f, e₁₁, gl2Mat], lie_zero, neg_zero, zero_add, hb₁₂,
        show f ![e₁₂] = 0 by simp [f, e₁₂, gl2Mat], add_zero, ← lie_skew e₁₂ e₁₁, neg_inj]
      exact hb₁₂
    rw [hb₁₂, (ceDiff (ZMod 3) gl2End gl2End 1 f).map_eq_zero_of_eq ![e₁₂, e₁₂] (i := 0) (j := 1)
        rfl (by decide), show (ceDiff (ZMod 3) gl2End gl2End 1 f) ![e₁₂, e₁₁] = e₁₂ by
        rw [altTwo_swap, hf_sq, neg_neg],
      hf_sq, lie_neg, hb₁₂, show ⁅e₁₂, -e₁₂⁆ = 0 by rw [lie_neg, lie_self, neg_zero]]
    intro heq
    have hc : (-1 : ZMod 3) + -1 = 0 := by
      simpa [e₁₂, gl2Mat] using congrArg Prod.fst (LinearMap.congr_fun heq (0, 1))
    revert hc; decide
  refine ⟨f, e₁₁, e₁₂, e₂₁, dStar2_dStar1 (ZMod 3) 3 gl2End gl2End (by decide) f, hstar, α, ?_⟩
  rw [doubleStarDiff_three, show ⁅e₁₂, e₂₁⁆ = e₁₁ - e₂₂ from gl2_bracket_e12_e21,
    show α ![e₁₁, e₁₂, e₂₁] = 0 by simp [α, gl2Det3, e₁₁, e₁₂, e₂₁, gl2Mat],
    show α ![e₁₁, e₁₁ - e₂₂, e₂₁] = e₁₁ by simp [α, gl2Det3, e₁₁, e₂₂, e₂₁, gl2Mat],
    show α ![e₁₁, e₁₁ - e₂₂, e₁₂] = 0 by simp [α, gl2Det3, e₁₁, e₂₂, e₁₂, gl2Mat],
    show α ![⁅e₁₁, e₂₁⁆, e₁₂, e₂₁] = 0 by simp [α, gl2Det3, e₁₂, gl2Mat],
    show α ![⁅e₁₁, e₁₂⁆, e₁₂, e₂₁] = 0 by simp [α, gl2Det3, e₁₂, gl2Mat]]
  simp only [lie_zero, sub_zero, add_zero]
  intro heq; have hc := LinearMap.congr_fun heq (1, 0); simp [e₁₁, gl2Mat] at hc

/-- Sharpness witness at `p = 3` showing that omitting `k = 0` in `(**)` collapses identically
to `0` on the trivial `gl₂(ZMod 3)`-module `ZMod 3`, whereas `doubleStarDiff` is nonzero. -/
theorem doubleStarDiff_omit_zero_trivial_counterexample :
    let L := Module.End (ZMod 3) (ZMod 3 × ZMod 3)
    let _ := LieRing.ofAssociativeRing (A := L)
    let M := TrivialLieModule (ZMod 3) L (ZMod 3)
    (∀ (α : L [⋀^Fin 3]→ₗ[ZMod 3] M) (x y₁ y₂ : L),
      (∑ i ∈ Finset.Ico (1 : ℕ) 3, ((i : ZMod 3)⁻¹.val) •
        ∑ w ∈ (Finset.univ : Finset (Fin (3 - 2) → Bool)).filter
            (fun w ↦ (Finset.univ.filter fun k : Fin (3 - 2) ↦ w k = true).card = i - 1),
          let l : List L := List.ofFn (fun t : Fin (3 - 2) ↦ if w t then y₁ else y₂)
          ∑ j ∈ Finset.range (3 - 1), (-1 : ℤ) ^ j • ∑ k ∈ Finset.Ico 1 (j + 1), j.choose k •
            (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆)
              (let x' := ((l.drop k).take (j - k)).foldl (fun acc a ↦ ⁅acc, a⁆) x
               match l.drop j with
               | [] => α ![x', y₁, y₂]
               | a :: rest => α ![x', rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆, a])) = 0) ∧
    (∃ (α : L [⋀^Fin 3]→ₗ[ZMod 3] M) (x y₁ y₂ : L),
      doubleStarDiff (ZMod 3) 3 L M α x y₁ y₂ ≠ 0) := by
  let _ := LieRing.ofAssociativeRing (A := gl2End)
  let M := TrivialLieModule (ZMod 3) gl2End (ZMod 3)
  refine ⟨fun α x y₁ y₂ ↦ ?_, ?_⟩
  · refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
    rw [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show Finset.Ico 1 1 = ∅ by decide, Finset.sum_empty, smul_zero, zero_add,
      show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Nat.choose_self, one_nsmul]
    rw [show ((List.ofFn fun t : Fin (3 - 2) ↦ if w t then y₁ else y₂).take 1) =
        [if w 0 then y₁ else y₂] by simp [List.ofFn_succ, List.ofFn_zero],
      List.foldr_cons, trivial_lie_zero gl2End M, smul_zero]
  · let e₁₁ := gl2Mat 1 0 0 0; let e₁₂ := gl2Mat 0 1 0 0
    let e₂₁ := gl2Mat 0 0 1 0; let e₂₂ := gl2Mat 0 0 0 1
    let α0 : gl2End [⋀^Fin 3]→ₗ[ZMod 3] ZMod 3 := gl2Det3 (1 : ZMod 3)
    let α : gl2End [⋀^Fin 3]→ₗ[ZMod 3] M :=
      ((TrivialLieModule.equiv (ZMod 3) gl2End (ZMod 3)).symm.toLinearMap).compAlternatingMap α0
    refine ⟨α, e₂₂, e₁₂, e₂₁, ?_⟩
    rw [doubleStarDiff_three, trivial_lie_zero gl2End M, trivial_lie_zero gl2End M]
    have hev (v : Fin 3 → gl2End) :
        TrivialLieModule.equiv (ZMod 3) gl2End (ZMod 3) (α v) = α0 v :=
      (TrivialLieModule.equiv (ZMod 3) gl2End (ZMod 3)).apply_symm_apply (α0 v)
    intro heq; have h0 := congrArg (TrivialLieModule.equiv (ZMod 3) gl2End (ZMod 3)) heq
    simp only [map_add, map_sub, map_zero, hev] at h0
    rw [show ⁅e₁₂, e₂₁⁆ = e₁₁ - e₂₂ from gl2_bracket_e12_e21,
      show α0 ![e₂₂, e₁₁ - e₂₂, e₂₁] = 1 by simp [α0, gl2Det3, e₁₁, e₂₂, e₂₁, gl2Mat],
      show α0 ![e₂₂, e₁₁ - e₂₂, e₁₂] = 0 by simp [α0, gl2Det3, e₁₂, gl2Mat],
      show α0 ![⁅e₂₂, e₂₁⁆, e₁₂, e₂₁] = 0 by simp [α0, gl2Det3, e₁₂, gl2Mat],
      show α0 ![⁅e₂₂, e₁₂⁆, e₁₂, e₂₁] = 0 by simp [α0, gl2Det3, e₁₂, gl2Mat]] at h0
    revert h0; decide

end Witnesses

end RestrictedLieAlgebra.Cohomology
