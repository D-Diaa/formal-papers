module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Basic

/-!
# Cube Identity, Bimultiplicativity, and Mumford's Quadratic Pullback Formula

For abelian varieties over an arbitrary field `K`, this module defines the universal three-variable
cube defect `Θ_A(L) ∈ Pic((A ×_K A) ×_K A)` (`cubeDefect`) and the cube identity predicate
`SatisfiesCubeIdentity`, and establishes its algebraic consequences:

* equivalence between `SatisfiesCubeIdentity A L` and left (hence bi-)multiplicativity of the
  Mumford commutator pairing `Λ_L(f, g)` (`satisfiesCubeIdentity_iff_mumfordCommutator_mul_left`);
* closure of `SatisfiesCubeIdentity` under multiplication, inversion, integer powers, pullback
  along abelian-variety homomorphisms, and inclusion of all primitive line-bundle classes;
* evaluation of `Λ_L([m]_A, [n]_A) = (L * [-1]_A^* L) ^ (m * n)` (`mumfordCommutator_mulBy`);
* Mumford's quadratic pullback formula
  `[n]_A^* L = L ^ ((n * (n + 1)) / 2) * ([-1]_A^* L) ^ ((n * (n - 1)) / 2)` (`pullback_mulBy`)
  and its symmetric specialization `[n]_A^* L = L ^ (n ^ 2)`
  (`pullback_mulBy_of_isSymmetricLineBundle`);
* canonical parity decomposition of `L ^ 2 = L_+ * L_-` into the symmetric cube-satisfying even
  part `L_+ = L * [-1]_A^* L` and the primitive odd part `L_- = L * ([-1]_A^* L)⁻¹`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.cubeProj₁` (`cubeProj₁_def`),
  `TauCeti.AlgebraicGeometry.AbelianVariety.cubeProj₂` (`cubeProj₂_def`),
  `TauCeti.AlgebraicGeometry.AbelianVariety.cubeProj₃` (`cubeProj₃_def`),
  `TauCeti.AlgebraicGeometry.AbelianVariety.cubeDefect`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity`: triple-product projections,
  universal cube defect `Θ_A(L)`, and the cube identity `Θ_A(L) = 1`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.satisfiesCubeIdentity_iff_mumfordCommutator_mul_left`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mumfordCommutator_mul_left`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mumfordCommutator_mul_right`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mumfordCommutatorLeftMonoidHom`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mumfordCommutatorRightMonoidHom`,
  and `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mumfordCommutator_mulBy`:
  bimultiplicativity of `mumfordCommutator`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.pullback_mulBy`,
  `SatisfiesCubeIdentity.pullback_mulBy_of_isSymmetricLineBundle`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isSymmetricLineBundle_mul_pullback_neg_one`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.SatisfiesCubeIdentity.mul_pullback_neg_one`, and
  `SatisfiesCubeIdentity.isPrimitiveLineBundle_mul_inv_pullback_neg_one`:
  Mumford's quadratic `[n]_A^*` formula and canonical parity decomposition.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Universal cube defect, bimultiplicativity, and Mumford's quadratic `[n]_A^*` formula -/

section CubeIdentity

/-- First factor projection `q₁ : (A ×_K A) ×_K A ⟶ A` on the triple product of `A`. -/
def cubeProj₁ (A : AbelianVariety K) : prod (prod A A) A ⟶ A :=
  prod.fst (prod A A) A ≫ prod.fst A A

theorem cubeProj₁_def (A : AbelianVariety K) :
    cubeProj₁ A = prod.fst (prod A A) A ≫ prod.fst A A := by rfl

/-- Second factor projection `q₂ : (A ×_K A) ×_K A ⟶ A` on the triple product of `A`. -/
def cubeProj₂ (A : AbelianVariety K) : prod (prod A A) A ⟶ A :=
  prod.fst (prod A A) A ≫ prod.snd A A

theorem cubeProj₂_def (A : AbelianVariety K) :
    cubeProj₂ A = prod.fst (prod A A) A ≫ prod.snd A A := by rfl

/-- Third factor projection `q₃ : (A ×_K A) ×_K A ⟶ A` on the triple product of `A`. -/
def cubeProj₃ (A : AbelianVariety K) : prod (prod A A) A ⟶ A :=
  prod.snd (prod A A) A

theorem cubeProj₃_def (A : AbelianVariety K) : cubeProj₃ A = prod.snd (prod A A) A := by rfl

@[simp, grind =]
theorem lift_cubeProj₁ {A B : AbelianVariety K} (f₁ f₂ g : B ⟶ A) :
    prod.lift (prod.lift f₁ f₂) g ≫ cubeProj₁ A = f₁ := by
  rw [cubeProj₁_def, ← Category.assoc, prod.lift_fst, prod.lift_fst]

@[simp, grind =]
theorem lift_cubeProj₂ {A B : AbelianVariety K} (f₁ f₂ g : B ⟶ A) :
    prod.lift (prod.lift f₁ f₂) g ≫ cubeProj₂ A = f₂ := by
  rw [cubeProj₂_def, ← Category.assoc, prod.lift_fst, prod.lift_snd]

@[simp, grind =]
theorem lift_cubeProj₃ {A B : AbelianVariety K} (f₁ f₂ g : B ⟶ A) :
    prod.lift (prod.lift f₁ f₂) g ≫ cubeProj₃ A = g := by
  rw [cubeProj₃_def, prod.lift_snd]

/-- The **universal cube defect** `Θ_A(L) ∈ Pic((A ×_K A) ×_K A)` of a line-bundle class
`L ∈ Pic(A)`:
`(q₁ * q₂ * q₃)^* L * ((q₁ * q₂)^* L)⁻¹ * ((q₁ * q₃)^* L)⁻¹ * ((q₂ * q₃)^* L)⁻¹ *
q₁^* L * q₂^* L * q₃^* L`. -/
def cubeDefect (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    LineBundleClass (prod (prod A A) A).toScheme :=
  LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)) L *
    (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₂ A)) L)⁻¹ *
    (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₃ A)) L)⁻¹ *
    (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₂ A * cubeProj₃ A)) L)⁻¹ *
    LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A)) L *
    LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₂ A)) L *
    LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₃ A)) L

/-- Unfolded formula for `cubeDefect`. -/
theorem cubeDefect_def (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    cubeDefect A L =
      LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)) L *
        (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₂ A)) L)⁻¹ *
        (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A * cubeProj₃ A)) L)⁻¹ *
        (LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₂ A * cubeProj₃ A)) L)⁻¹ *
        LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₁ A)) L *
        LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₂ A)) L *
        LineBundleClass.pullback (Hom.toSchemeHom (cubeProj₃ A)) L := by rfl

@[simp]
theorem cubeDefect_one (A : AbelianVariety K) : cubeDefect A 1 = 1 := by simp [cubeDefect_def]

/-- The universal cube defect `cubeDefect A` is multiplicative in the line-bundle class. -/
theorem cubeDefect_mul (A : AbelianVariety K) (L M : LineBundleClass A.toScheme) :
    cubeDefect A (L * M) = cubeDefect A L * cubeDefect A M := by
  simp only [cubeDefect_def, LineBundleClass.pullback_mul, mul_inv_rev]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The universal cube defect `cubeDefect A` preserves inverses of line-bundle classes. -/
theorem cubeDefect_inv (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    cubeDefect A L⁻¹ = (cubeDefect A L)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cubeDefect_mul, inv_mul_cancel, cubeDefect_one]

/-- The universal cube defect `cubeDefect A` preserves integer powers of line-bundle classes. -/
theorem cubeDefect_zpow (A : AbelianVariety K) (L : LineBundleClass A.toScheme) (n : ℤ) :
    cubeDefect A (L ^ n) = (cubeDefect A L) ^ n := by
  let φ : LineBundleClass A.toScheme →* LineBundleClass (prod (prod A A) A).toScheme :=
    MonoidHom.mk' (cubeDefect A) (cubeDefect_mul A)
  exact φ.map_zpow L n

/-- Pulling back `cubeDefect A L` along the triple pairing `prod.lift (prod.lift f₁ f₂) g` computes
the left-multiplicativity defect `Λ_L(f₁ * f₂, g) * (Λ_L(f₁, g))⁻¹ * (Λ_L(f₂, g))⁻¹`. -/
theorem pullback_lift_cubeDefect {A B : AbelianVariety K} (L : LineBundleClass A.toScheme)
    (f₁ f₂ g : B ⟶ A) :
    LineBundleClass.pullback (Hom.toSchemeHom (prod.lift (prod.lift f₁ f₂) g))
        (cubeDefect A L) =
      mumfordCommutator L (f₁ * f₂) g * (mumfordCommutator L f₁ g)⁻¹ *
        (mumfordCommutator L f₂ g)⁻¹ := by
  simp only [cubeDefect_def, mumfordCommutator_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp,
    Hom.comp_mul, lift_cubeProj₁, lift_cubeProj₂, lift_cubeProj₃, mul_inv_rev, inv_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- A line-bundle class `L ∈ Pic(A)` **satisfies the cube identity** if its universal cube defect
`Θ_A(L)` vanishes in `Pic((A ×_K A) ×_K A)`. -/
def SatisfiesCubeIdentity (A : AbelianVariety K) (L : LineBundleClass A.toScheme) : Prop :=
  cubeDefect A L = 1

theorem satisfiesCubeIdentity_def (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    SatisfiesCubeIdentity A L = (cubeDefect A L = 1) := by rfl

@[simp, grind =]
theorem satisfiesCubeIdentity_iff {A : AbelianVariety K} {L : LineBundleClass A.toScheme} :
    SatisfiesCubeIdentity A L ↔ cubeDefect A L = 1 := Iff.rfl

/-- The trivial line-bundle class `1` satisfies the cube identity on every abelian variety. -/
theorem satisfiesCubeIdentity_one (A : AbelianVariety K) : SatisfiesCubeIdentity A 1 := by simp

/-- **Equivalence between the cube identity and left multiplicativity of the Mumford pairing.**
`L ∈ Pic(A)` satisfies `Θ_A(L) = 1` if and only if for every abelian variety `B` over `K` and all
homomorphisms `f₁, f₂, g : B ⟶ A`, `Λ_L(f₁ * f₂, g) = Λ_L(f₁, g) * Λ_L(f₂, g)`. -/
theorem satisfiesCubeIdentity_iff_mumfordCommutator_mul_left {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} :
    SatisfiesCubeIdentity A L ↔
      ∀ (B : AbelianVariety K) (f₁ f₂ g : B ⟶ A),
        mumfordCommutator L (f₁ * f₂) g = mumfordCommutator L f₁ g * mumfordCommutator L f₂ g := by
  rw [satisfiesCubeIdentity_iff]
  constructor
  · intro hL B f₁ f₂ g
    have hp := pullback_lift_cubeDefect L f₁ f₂ g
    rw [hL, LineBundleClass.pullback_one] at hp
    rw [mul_assoc, ← mul_inv_rev, mul_comm (mumfordCommutator L f₂ g), eq_comm, mul_inv_eq_one]
      at hp
    exact hp
  · intro h
    have hspec := pullback_lift_cubeDefect L (cubeProj₁ A) (cubeProj₂ A) (cubeProj₃ A)
    have hid : prod.lift (prod.lift (cubeProj₁ A) (cubeProj₂ A)) (cubeProj₃ A) =
        𝟙 (prod (prod A A) A) := by
      apply prod.hom_ext
      · apply prod.hom_ext <;> simp [cubeProj₁_def, cubeProj₂_def]
      · simp [cubeProj₃_def]
    rw [hid, Hom.toSchemeHom_id, LineBundleClass.pullback_id,
      h (prod (prod A A) A) (cubeProj₁ A) (cubeProj₂ A) (cubeProj₃ A)] at hspec
    refine hspec.trans ?_
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel

/-- Every primitive line-bundle class satisfies the cube identity. -/
theorem IsPrimitiveLineBundle.satisfiesCubeIdentity {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : IsPrimitiveLineBundle A L) :
    SatisfiesCubeIdentity A L := by
  rw [satisfiesCubeIdentity_iff_mumfordCommutator_mul_left]
  intro B f₁ f₂ g
  have h1 : ∀ u v : B ⟶ A, mumfordCommutator L u v = 1 := fun u v ↦ by
    rw [mumfordCommutator_eq_pullback_universal,
      isPrimitiveLineBundle_iff_mumfordCommutator_eq_one.mp hL, LineBundleClass.pullback_one]
  rw [h1, h1, h1, _root_.mul_one]

namespace SatisfiesCubeIdentity

variable {A B : AbelianVariety K} {L M : LineBundleClass A.toScheme}

/-- Cube-satisfying line-bundle classes are closed under multiplication in `Pic(A)`. -/
theorem mul (hL : SatisfiesCubeIdentity A L) (hM : SatisfiesCubeIdentity A M) :
    SatisfiesCubeIdentity A (L * M) := by
  rw [satisfiesCubeIdentity_iff] at hL hM ⊢
  rw [cubeDefect_mul, hL, hM, _root_.mul_one]

/-- Cube-satisfying line-bundle classes are closed under inversion in `Pic(A)`. -/
theorem inv (hL : SatisfiesCubeIdentity A L) :
    SatisfiesCubeIdentity A L⁻¹ := by
  rw [satisfiesCubeIdentity_iff] at hL ⊢
  rw [cubeDefect_inv, hL, inv_one]

/-- Cube-satisfying line-bundle classes are closed under integer powers in `Pic(A)`. -/
theorem zpow (hL : SatisfiesCubeIdentity A L) (n : ℤ) :
    SatisfiesCubeIdentity A (L ^ n) := by
  rw [satisfiesCubeIdentity_iff] at hL ⊢
  rw [cubeDefect_zpow, hL, one_zpow]

/-- Cube-satisfying line-bundle classes are closed under natural powers in `Pic(A)`. -/
theorem pow (hL : SatisfiesCubeIdentity A L) (n : ℕ) : SatisfiesCubeIdentity A (L ^ n) :=
  zpow_natCast L n ▸ hL.zpow n

/-- Under the cube identity, `mumfordCommutator L` is multiplicative in its left argument. -/
theorem mumfordCommutator_mul_left (hL : SatisfiesCubeIdentity A L) (f₁ f₂ g : B ⟶ A) :
    mumfordCommutator L (f₁ * f₂) g = mumfordCommutator L f₁ g * mumfordCommutator L f₂ g :=
  satisfiesCubeIdentity_iff_mumfordCommutator_mul_left.mp hL B f₁ f₂ g

/-- Under the cube identity, `mumfordCommutator L` is multiplicative in its right argument. -/
theorem mumfordCommutator_mul_right (hL : SatisfiesCubeIdentity A L) (f g₁ g₂ : B ⟶ A) :
    mumfordCommutator L f (g₁ * g₂) = mumfordCommutator L f g₁ * mumfordCommutator L f g₂ := by
  rw [mumfordCommutator_comm L f (g₁ * g₂), hL.mumfordCommutator_mul_left g₁ g₂ f,
    mumfordCommutator_comm L g₁ f, mumfordCommutator_comm L g₂ f]

/-- Pullback along any homomorphism `φ : B ⟶ A` preserves `SatisfiesCubeIdentity`. -/
theorem pullback (hL : SatisfiesCubeIdentity A L) (φ : B ⟶ A) :
    SatisfiesCubeIdentity B (LineBundleClass.pullback (Hom.toSchemeHom φ) L) := by
  rw [satisfiesCubeIdentity_iff_mumfordCommutator_mul_left]
  intro C f₁ f₂ g
  have hcomm : ∀ u v : C ⟶ B,
      mumfordCommutator (LineBundleClass.pullback (Hom.toSchemeHom φ) L) u v =
        mumfordCommutator L (u ≫ φ) (v ≫ φ) := fun u v ↦ by
    simp only [mumfordCommutator_def, LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp,
      Hom.mul_comp]
  rw [hcomm, hcomm, hcomm, Hom.mul_comp]
  exact hL.mumfordCommutator_mul_left (f₁ ≫ φ) (f₂ ≫ φ) (g ≫ φ)

/-- Left group homomorphism `(B ⟶ A) →* Pic(B)` attached to `g : B ⟶ A` under `hL`. -/
def mumfordCommutatorLeftMonoidHom (hL : SatisfiesCubeIdentity A L) (g : B ⟶ A) :
    (B ⟶ A) →* LineBundleClass B.toScheme where
  toFun f := mumfordCommutator L f g
  map_one' := mumfordCommutator_one_left L g
  map_mul' f₁ f₂ := hL.mumfordCommutator_mul_left f₁ f₂ g

@[simp, grind =]
theorem mumfordCommutatorLeftMonoidHom_apply (hL : SatisfiesCubeIdentity A L) (g f : B ⟶ A) :
    hL.mumfordCommutatorLeftMonoidHom g f = mumfordCommutator L f g := by rfl

/-- Right group homomorphism `(B ⟶ A) →* Pic(B)` attached to `f : B ⟶ A` under `hL`. -/
def mumfordCommutatorRightMonoidHom (hL : SatisfiesCubeIdentity A L) (f : B ⟶ A) :
    (B ⟶ A) →* LineBundleClass B.toScheme where
  toFun g := mumfordCommutator L f g
  map_one' := mumfordCommutator_one_right L f
  map_mul' g₁ g₂ := hL.mumfordCommutator_mul_right f g₁ g₂

@[simp, grind =]
theorem mumfordCommutatorRightMonoidHom_apply (hL : SatisfiesCubeIdentity A L) (f g : B ⟶ A) :
    hL.mumfordCommutatorRightMonoidHom f g = mumfordCommutator L f g := by rfl

/-- Under the cube identity, `mumfordCommutator L` commutes with pointwise inversion on the left. -/
theorem mumfordCommutator_inv_left (hL : SatisfiesCubeIdentity A L) (f g : B ⟶ A) :
    mumfordCommutator L f⁻¹ g = (mumfordCommutator L f g)⁻¹ :=
  (hL.mumfordCommutatorLeftMonoidHom g).map_inv f

/-- Under the cube identity, `mumfordCommutator L` commutes with pointwise inversion on the
right. -/
theorem mumfordCommutator_inv_right (hL : SatisfiesCubeIdentity A L) (f g : B ⟶ A) :
    mumfordCommutator L f g⁻¹ = (mumfordCommutator L f g)⁻¹ :=
  (hL.mumfordCommutatorRightMonoidHom f).map_inv g

/-- Under the cube identity, `mumfordCommutator L` pulls integer powers out of the left argument. -/
theorem mumfordCommutator_zpow_left (hL : SatisfiesCubeIdentity A L) (f g : B ⟶ A) (n : ℤ) :
    mumfordCommutator L (f ^ n) g = (mumfordCommutator L f g) ^ n :=
  (hL.mumfordCommutatorLeftMonoidHom g).map_zpow f n

/-- Under the cube identity, `mumfordCommutator L` pulls integer powers out of the right
argument. -/
theorem mumfordCommutator_zpow_right (hL : SatisfiesCubeIdentity A L) (f g : B ⟶ A) (n : ℤ) :
    mumfordCommutator L f (g ^ n) = (mumfordCommutator L f g) ^ n :=
  (hL.mumfordCommutatorRightMonoidHom f).map_zpow g n

/-- Under the cube identity, `Λ_L(𝟙 A, 𝟙 A) = L * [-1]_A^* L`. -/
theorem mumfordCommutator_id_id (hL : SatisfiesCubeIdentity A L) :
    mumfordCommutator L (𝟙 A) (𝟙 A) =
      L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L := by
  have hinv := hL.mumfordCommutator_inv_right (𝟙 A) (𝟙 A)
  have hneg : (𝟙 A)⁻¹ = mulBy A (-1) := by simp
  rw [hneg, mumfordCommutator_def, ← mulBy_one A, ← mulBy_add, add_neg_cancel,
    pullback_mulBy_zero, _root_.one_mul, mulBy_one, Hom.toSchemeHom_id,
    LineBundleClass.pullback_id, ← mul_inv_rev,
    mul_comm (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L), inv_inj] at hinv
  exact hinv.symm

/-- Under the cube identity, `Λ_L([m]_A, [n]_A) = (L * [-1]_A^* L) ^ (m * n)` for all
`m, n : ℤ`. -/
theorem mumfordCommutator_mulBy (hL : SatisfiesCubeIdentity A L) (m n : ℤ) :
    mumfordCommutator L (mulBy A m) (mulBy A n) =
      (L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) ^ (m * n) := by
  rw [mulBy_eq_zpow A m, mulBy_eq_zpow A n, hL.mumfordCommutator_zpow_left,
    hL.mumfordCommutator_zpow_right, hL.mumfordCommutator_id_id, ← zpow_mul, Int.mul_comm n m]

end SatisfiesCubeIdentity

private lemma add_one_mul_add_two_ediv_two (n : ℤ) :
    ((n + 1) * (n + 1 + 1)) / 2 = (n * (n + 1)) / 2 + (n + 1) := by
  obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self n)
  have h : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by linear_combination hq
  rw [h, hq, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma add_one_mul_sub_one_ediv_two (n : ℤ) :
    ((n + 1) * (n + 1 - 1)) / 2 = (n * (n - 1)) / 2 + n := by
  obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self n)
  have h : (n + 1) * (n + 1 - 1) = 2 * (q + n) := by linear_combination hq
  rw [h, hq, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma ediv_two_add_ediv_two_eq_sq (n : ℤ) :
    (n * (n + 1)) / 2 + (n * (n - 1)) / 2 = n ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self n)
  obtain ⟨q₂, hq₂⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self n)
  have hsum : 2 * (q₁ + q₂) = 2 * n ^ 2 := by linear_combination hq₁.symm + hq₂.symm
  rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  omega

namespace SatisfiesCubeIdentity

variable {A : AbelianVariety K} {L : LineBundleClass A.toScheme}

private lemma pullback_mulBy_add_one (hL : SatisfiesCubeIdentity A L) (n : ℤ) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (n + 1))) L =
      LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) L *
        L ^ (n + 1) *
        (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) ^ n := by
  have hcomm := hL.mumfordCommutator_mulBy n 1
  rw [mul_one, mumfordCommutator_def, ← mulBy_add, mulBy_one, Hom.toSchemeHom_id,
    LineBundleClass.pullback_id, mul_assoc, ← mul_inv_rev, mul_comm L,
    mul_inv_eq_iff_eq_mul, mul_zpow] at hcomm
  rw [hcomm, zpow_add_one L n]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- **Mumford's quadratic `[n]_A^*` pullback formula.** If `L ∈ Pic(A)` satisfies the cube identity,
then for every integer `n : ℤ`,
`[n]_A^* L = L ^ ((n * (n + 1)) / 2) * ([-1]_A^* L) ^ ((n * (n - 1)) / 2)`. -/
theorem pullback_mulBy (hL : SatisfiesCubeIdentity A L) (n : ℤ) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) L =
      L ^ ((n * (n + 1)) / 2) *
        (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) ^ ((n * (n - 1)) / 2) := by
  induction n using Int.induction_on with
  | zero =>
    rw [pullback_mulBy_zero]
    simp
  | succ k ih =>
    have hk := hL.pullback_mulBy_add_one (k : ℤ)
    rw [ih] at hk
    rw [hk, add_one_mul_add_two_ediv_two (k : ℤ), add_one_mul_sub_one_ediv_two (k : ℤ),
      zpow_add L ((k : ℤ) * ((k : ℤ) + 1) / 2) ((k : ℤ) + 1),
      zpow_add _ ((k : ℤ) * ((k : ℤ) - 1) / 2) (k : ℤ)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  | pred k ih =>
    let m : ℤ := -(k : ℤ) - 1
    have hm : m + 1 = -(k : ℤ) := by dsimp [m]; ring
    have hstep := hL.pullback_mulBy_add_one m
    rw [hm, ih, show -(k : ℤ) = m + 1 from hm.symm,
      add_one_mul_add_two_ediv_two m, add_one_mul_sub_one_ediv_two m,
      zpow_add L (m * (m + 1) / 2) (m + 1), zpow_add _ (m * (m - 1) / 2) m] at hstep
    change LineBundleClass.pullback (Hom.toSchemeHom (mulBy A m)) L =
      L ^ (m * (m + 1) / 2) *
        LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ (m * (m - 1) / 2)
    apply Additive.ofMul.injective
    have hstep' := congrArg Additive.ofMul hstep
    simp only [ofMul_mul] at hstep' ⊢
    refine add_right_cancel (b := Additive.ofMul (L ^ (m + 1)) +
      Additive.ofMul ((LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) ^ m)) ?_
    calc
      Additive.ofMul (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A m)) L) +
          (Additive.ofMul (L ^ (m + 1)) +
            Additive.ofMul (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ m))
        = Additive.ofMul (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A m)) L) +
            Additive.ofMul (L ^ (m + 1)) +
            Additive.ofMul (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ m) := by
          abel
      _ = Additive.ofMul (L ^ (m * (m + 1) / 2)) + Additive.ofMul (L ^ (m + 1)) +
            (Additive.ofMul
              (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ (m * (m - 1) / 2)) +
              Additive.ofMul
                (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ m)) := hstep'.symm
      _ = (Additive.ofMul (L ^ (m * (m + 1) / 2)) +
            Additive.ofMul
              (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ (m * (m - 1) / 2))) +
            (Additive.ofMul (L ^ (m + 1)) +
              Additive.ofMul
                (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L ^ m)) := by abel

/-- **Quadratic pullback law for symmetric cube-satisfying line bundles.** If `L ∈ Pic(A)` satisfies
the cube identity and is symmetric (`[-1]_A^* L = L`), then `[n]_A^* L = L ^ (n ^ 2)` for every
`n : ℤ`. -/
theorem pullback_mulBy_of_isSymmetricLineBundle (hL : SatisfiesCubeIdentity A L)
    (hsym : IsSymmetricLineBundle A L) (n : ℤ) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) L = L ^ (n ^ 2) := by
  rw [hL.pullback_mulBy n, isSymmetricLineBundle_iff.mp hsym, ← zpow_add,
    ediv_two_add_ediv_two_eq_sq]

/-- The even part `L_+ = L * [-1]_A^* L` of any line-bundle class `L` is symmetric. -/
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.isSymmetricLineBundle_mul_pullback_neg_one
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    IsSymmetricLineBundle A
      (L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) := by
  rw [isSymmetricLineBundle_iff, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp,
    ← Hom.toSchemeHom_comp, ← mulBy_mul, show (-1 : ℤ) * (-1) = 1 by norm_num, mulBy_one,
    Hom.toSchemeHom_id, LineBundleClass.pullback_id, mul_comm]

/-- If `L` satisfies the cube identity, then its even part `L_+ = L * [-1]_A^* L` also satisfies
the cube identity. -/
theorem mul_pullback_neg_one (hL : SatisfiesCubeIdentity A L) :
    SatisfiesCubeIdentity A
      (L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) :=
  hL.mul (hL.pullback (mulBy A (-1)))

/-- **Parity decomposition (odd part).** If `L ∈ Pic(A)` satisfies the cube identity, then its odd
part `L_- = L * ([-1]_A^* L)⁻¹` is primitive (`IsPrimitiveLineBundle`). Consequently `L ^ 2 =
L_+ * L_-` decomposes into a symmetric cube-satisfying class and a primitive class. -/
theorem isPrimitiveLineBundle_mul_inv_pullback_neg_one (hL : SatisfiesCubeIdentity A L) :
    IsPrimitiveLineBundle A
      (L * (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L)⁻¹) := by
  rw [isPrimitiveLineBundle_iff_mumfordCommutator_eq_one, mumfordCommutator_mul_bundle,
    mumfordCommutator_inv_bundle]
  have hneg : mumfordCommutator (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L)
      (prod.fst A A) (prod.snd A A) =
      mumfordCommutator L (prod.fst A A) (prod.snd A A) := by
    have hpull : ∀ f : prod A A ⟶ A,
        LineBundleClass.pullback (Hom.toSchemeHom f)
          (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L) =
        LineBundleClass.pullback (Hom.toSchemeHom f⁻¹) L := fun f ↦ by
      rw [LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp, ← mulBy_comp, mulBy_neg,
        mulBy_one, Hom.inv_comp, Category.id_comp]
    rw [mumfordCommutator_def, hpull, hpull, hpull, mul_inv_rev, mul_comm (prod.snd A A)⁻¹,
      ← mumfordCommutator_def, hL.mumfordCommutator_inv_left, hL.mumfordCommutator_inv_right,
      inv_inv]
  rw [hneg, mul_inv_cancel]

end SatisfiesCubeIdentity

end CubeIdentity

end

end AbelianVariety

end TauCeti.AlgebraicGeometry

end
