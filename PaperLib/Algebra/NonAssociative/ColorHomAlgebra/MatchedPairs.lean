module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Bimodules

import Mathlib.Tactic.Abel

/-!
# Matched Pairs and Bicrossed Products of Color Hom-Algebras

This module develops matched pairs and bicrossed products (`A ⋈ B` on `A × B`) for the three
classes of $\Gamma$-graded color Hom-algebras over a commutative ring $R$:

1. **$\varepsilon$-Commutative Hom-associative color Hom-algebras**:
   - `PaperLib.ColorHom.CommHomAssociative.MatchedPair` (with symmetry `MatchedPair.swap`,
     `MatchedPair.swap_bimodA`, `MatchedPair.swap_bimodB`),
   - `PaperLib.ColorHom.CommHomAssociative.bicrossedProduct` (with `bicrossedProduct_mul` and
     `bicrossedProduct_twist`).
2. **Hom-Novikov color Hom-algebras**:
   - `PaperLib.ColorHom.HomNovikov.MatchedPair` (with symmetry `MatchedPair.swap`,
     `MatchedPair.swap_bimodA`, `MatchedPair.swap_bimodB`),
   - `PaperLib.ColorHom.HomNovikov.bicrossedProduct` (with `bicrossedProduct_mul` and
     `bicrossedProduct_twist`).
3. **Hom-Lie color Hom-algebras**:
   - `PaperLib.ColorHom.HomLie.MatchedPair` (with symmetry `MatchedPair.swap`,
     `MatchedPair.swap_repA`, `MatchedPair.swap_repB`),
   - `PaperLib.ColorHom.HomLie.bicrossedProduct` (with `bicrossedProduct_bracket` and
     `bicrossedProduct_twist`).

## Main declarations

- `PaperLib.ColorHom.CommHomAssociative.MatchedPair`,
  `PaperLib.ColorHom.CommHomAssociative.MatchedPair.swap`,
  `PaperLib.ColorHom.CommHomAssociative.MatchedPair.swap_bimodA`,
  `PaperLib.ColorHom.CommHomAssociative.MatchedPair.swap_bimodB`,
  `PaperLib.ColorHom.CommHomAssociative.bicrossedProduct`,
  `PaperLib.ColorHom.CommHomAssociative.bicrossedProduct_mul`,
  `PaperLib.ColorHom.CommHomAssociative.bicrossedProduct_twist`.
- `PaperLib.ColorHom.HomNovikov.MatchedPair`,
  `PaperLib.ColorHom.HomNovikov.MatchedPair.swap`,
  `PaperLib.ColorHom.HomNovikov.MatchedPair.swap_bimodA`,
  `PaperLib.ColorHom.HomNovikov.MatchedPair.swap_bimodB`,
  `PaperLib.ColorHom.HomNovikov.bicrossedProduct`,
  `PaperLib.ColorHom.HomNovikov.bicrossedProduct_mul`,
  `PaperLib.ColorHom.HomNovikov.bicrossedProduct_twist`.
- `PaperLib.ColorHom.HomLie.MatchedPair`,
  `PaperLib.ColorHom.HomLie.MatchedPair.swap`,
  `PaperLib.ColorHom.HomLie.MatchedPair.swap_repA`,
  `PaperLib.ColorHom.HomLie.MatchedPair.swap_repB`,
  `PaperLib.ColorHom.HomLie.bicrossedProduct`,
  `PaperLib.ColorHom.HomLie.bicrossedProduct_bracket`,
  `PaperLib.ColorHom.HomLie.bicrossedProduct_twist`.
-/

public section

namespace PaperLib.ColorHom

/-! ### 1. Matched pairs of `ε`-commutative Hom-associative color Hom-algebras -/

namespace CommHomAssociative

section MatchedPair

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}

/-- A matched pair of `ε`-commutative Hom-associative color Hom-algebras `CA` and `CB` consists of
mutual bimodule structures `(sA, β, B)` of `CA` and `(sB, α, A)` of `CB` satisfying the four
compatibility identities (`condB1`, `condB2`, `condA1`, `condA2`). -/
@[ext]
structure MatchedPair (CA : CommHomAssociative R Γ A 𝒜 ε)
    (CB : CommHomAssociative R Γ B ℬ ε) where
  /-- Bimodule structure of `CA` on `B`. -/
  bimodA : Bimodule ℬ CA
  /-- Bimodule structure of `CB` on `A`. -/
  bimodB : Bimodule 𝒜 CB
  /-- Twist compatibility on `B`: `bimodA.twist = CB.twist`. -/
  twistA_eq : bimodA.twist = CB.twist
  /-- Twist compatibility on `A`: `bimodB.twist = CA.twist`. -/
  twistB_eq : bimodB.twist = CA.twist
  /-- First matched-pair compatibility condition on `B`. -/
  condB1 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    ε k i • CB.mul (CB.twist a) (bimodA.act x b) +
        ε j (k + i) • bimodA.act (bimodB.act b x) (CB.twist a) =
      ε (j + k) i • bimodA.act (CA.twist x) (CB.mul a b)
  /-- Second matched-pair compatibility condition on `B`. -/
  condB2 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    CB.mul (CB.twist a) (bimodA.act x b) +
        (ε j (i + k) * ε i k) • bimodA.act (bimodB.act b x) (CB.twist a) =
      ε j i • CB.mul (bimodA.act x a) (CB.twist b) +
        bimodA.act (bimodB.act a x) (CB.twist b)
  /-- First matched-pair compatibility condition on `A`. -/
  condA1 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    ε j k • CA.mul (CA.twist x) (bimodB.act a y) +
        ε i (j + k) • bimodB.act (bimodA.act y a) (CA.twist x) =
      ε (i + j) k • bimodB.act (CB.twist a) (CA.mul x y)
  /-- Second matched-pair compatibility condition on `A`. -/
  condA2 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    CA.mul (CA.twist x) (bimodB.act a y) +
        (ε i (k + j) * ε k j) • bimodB.act (bimodA.act y a) (CA.twist x) =
      ε i k • CA.mul (bimodB.act a x) (CA.twist y) +
        bimodB.act (bimodA.act x a) (CA.twist y)

/-- Symmetry of `CommHomAssociative.MatchedPair`: swapping `A` and `B` yields a matched pair
of `CB` and `CA`. -/
def MatchedPair.swap {CA : CommHomAssociative R Γ A 𝒜 ε} {CB : CommHomAssociative R Γ B ℬ ε}
    (MP : MatchedPair CA CB) : MatchedPair CB CA where
  bimodA := MP.bimodB
  bimodB := MP.bimodA
  twistA_eq := MP.twistB_eq
  twistB_eq := MP.twistA_eq
  condB1 {_ _ _ _ _ _} hx ha hb := MP.condA1 ha hb hx
  condB2 {_ _ _ _ _ _} hx ha hb := MP.condA2 ha hb hx
  condA1 {_ _ _ _ _ _} hx hy ha := MP.condB1 ha hx hy
  condA2 {_ _ _ _ _ _} hx hy ha := MP.condB2 ha hx hy

/-- First bimodule of `MP.swap` coincides with `MP.bimodB`. -/
@[simp]
theorem MatchedPair.swap_bimodA {CA : CommHomAssociative R Γ A 𝒜 ε}
    {CB : CommHomAssociative R Γ B ℬ ε} (MP : MatchedPair CA CB) :
    MP.swap.bimodA = MP.bimodB := by rfl

/-- Second bimodule of `MP.swap` coincides with `MP.bimodA`. -/
@[simp]
theorem MatchedPair.swap_bimodB {CA : CommHomAssociative R Γ A 𝒜 ε}
    {CB : CommHomAssociative R Γ B ℬ ε} (MP : MatchedPair CA CB) :
    MP.swap.bimodB = MP.bimodA := by rfl

/-- Helper proving the `A`-component of Hom-associativity for the bicrossed product. -/
private lemma bicrossed_assoc_fst [IsSkewInvolutiveBicharacter ε]
    {CA : CommHomAssociative R Γ A 𝒜 ε} {CB : CommHomAssociative R Γ B ℬ ε}
    (MP : MatchedPair CA CB) {i j k : Γ} {x y z : A} {a b c : B}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k)
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ k) :
    CA.mul (CA.twist x) (CA.mul y z + MP.bimodB.act b z + ε j k • MP.bimodB.act c y) +
        MP.bimodB.act (CB.twist a)
          (CA.mul y z + MP.bimodB.act b z + ε j k • MP.bimodB.act c y) +
        ε i (j + k) •
          MP.bimodB.act (CB.mul b c + MP.bimodA.act y c + ε j k • MP.bimodA.act z b)
            (CA.twist x) =
      CA.mul (CA.mul x y + MP.bimodB.act a y + ε i j • MP.bimodB.act b x) (CA.twist z) +
        MP.bimodB.act (CB.mul a b + MP.bimodA.act x b + ε i j • MP.bimodA.act y a)
          (CA.twist z) +
        ε (i + j) k • MP.bimodB.act (CB.twist c)
          (CA.mul x y + MP.bimodB.act a y + ε i j • MP.bimodB.act b x) := by
  have htB : MP.bimodB.twist = CA.twist := MP.twistB_eq
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    smul_add, smul_smul]
  have hAA : CA.mul (CA.twist x) (CA.mul y z) = CA.mul (CA.mul x y) (CA.twist z) :=
    CA.hom_assoc hx hy hz
  have hB1 : MP.bimodB.act (CB.twist a) (MP.bimodB.act b z) =
      MP.bimodB.act (CB.mul a b) (CA.twist z) := by
    rw [← htB, ← MP.bimodB.act_mul ha hb hz]
  have hB2 : ε j k • MP.bimodB.act (CB.twist a) (MP.bimodB.act c y) =
      ε (i + j) k • MP.bimodB.act (CB.twist c) (MP.bimodB.act a y) := by
    have h1 := MP.bimodB.act_mul ha hc hy
    have h2 := MP.bimodB.act_mul hc ha hy
    have hc_comm : CB.mul a c = ε i k • CB.mul c a := CB.mul_comm ha hc
    rw [← h1, hc_comm, LinearMap.map_smul_of_tower, LinearMap.smul_apply, h2, smul_smul,
      eps_add_left ε, _root_.mul_comm (ε j k) (ε i k)]
  have hB3 : ε i (j + k) • MP.bimodB.act (CB.mul b c) (CA.twist x) =
      (ε (i + j) k * ε i j) • MP.bimodB.act (CB.twist c) (MP.bimodB.act b x) := by
    have h1 := MP.bimodB.act_mul hc hb hx
    have hc_comm : CB.mul b c = ε j k • CB.mul c b := CB.mul_comm hb hc
    rw [hc_comm, LinearMap.map_smul_of_tower, LinearMap.smul_apply, ← htB, h1, smul_smul,
      eps_add_right ε, eps_add_left ε]
    congr 1; ac_rfl
  have hMP_xyc : ε j k • CA.mul (CA.twist x) (MP.bimodB.act c y) +
        ε i (j + k) • MP.bimodB.act (MP.bimodA.act y c) (CA.twist x) =
      ε (i + j) k • MP.bimodB.act (CB.twist c) (CA.mul x y) :=
    MP.condA1 hx hy hc
  have hMP_xzb : CA.mul (CA.twist x) (MP.bimodB.act b z) +
        (ε i (j + k) * ε j k) • MP.bimodB.act (MP.bimodA.act z b) (CA.twist x) =
      ε i j • CA.mul (MP.bimodB.act b x) (CA.twist z) +
        MP.bimodB.act (MP.bimodA.act x b) (CA.twist z) := by
    simpa only [add_comm k j] using MP.condA2 hx hz hb
  have hMP_zya : MP.bimodB.act (CB.twist a) (CA.mul y z) =
      CA.mul (MP.bimodB.act a y) (CA.twist z) +
        ε i j • MP.bimodB.act (MP.bimodA.act y a) (CA.twist z) := by
    have h1 := MP.condA1 hz hy ha
    have h1' := congrArg (fun v ↦ ε i (k + j) • v) h1
    simp only [smul_add, smul_smul, eps_mul_swap, one_smul] at h1'
    have hzy : CA.mul z y = ε k j • CA.mul y z := CA.mul_comm hz hy
    have hcomm_z : CA.mul (CA.twist z) (MP.bimodB.act a y) =
        ε k (i + j) • CA.mul (MP.bimodB.act a y) (CA.twist z) := by
      have ha_comm := CA.mul_comm (CA.twist_even hz) (MP.bimodB.act_even ha hy)
      simpa only [add_comm i j] using ha_comm
    rw [hzy, LinearMap.map_smul_of_tower, hcomm_z, smul_smul] at h1'
    have h1'' := congrArg (fun v ↦ ε j k • v) h1'
    simp only [smul_add, smul_smul] at h1''
    have crhs : ε j k * ε k j = 1 := eps_mul_swap ε j k
    have cl1 : ε j k * (ε i (k + j) * ε j i * ε k (i + j)) = 1 := by
      simp only [eps_add_right]
      calc
        ε j k * (ε i k * ε i j * ε j i * (ε k i * ε k j))
            = (ε j k * ε k j) * (ε i k * ε k i) * (ε i j * ε j i) := by ac_rfl
        _ = 1 * 1 * 1 := by rw [eps_mul_swap, eps_mul_swap, eps_mul_swap]
        _ = 1 := by rw [mul_one, mul_one]
    have cl2 : ε j k * (ε i (k + j) * ε k (j + i)) = ε i j := by
      simp only [eps_add_right]
      calc
        ε j k * (ε i k * ε i j * (ε k j * ε k i))
            = (ε j k * ε k j) * (ε i k * ε k i) * ε i j := by ac_rfl
        _ = 1 * 1 * ε i j := by rw [eps_mul_swap, eps_mul_swap]
        _ = ε i j := by rw [mul_one, one_mul]
    rw [crhs, cl1, cl2, one_smul, one_smul] at h1''
    exact h1''.symm
  calc
    _ = CA.mul (CA.twist x) (CA.mul y z) +
          MP.bimodB.act (CB.twist a) (MP.bimodB.act b z) +
          ε j k • MP.bimodB.act (CB.twist a) (MP.bimodB.act c y) +
          ε i (j + k) • MP.bimodB.act (CB.mul b c) (CA.twist x) +
          (ε j k • CA.mul (CA.twist x) (MP.bimodB.act c y) +
            ε i (j + k) • MP.bimodB.act (MP.bimodA.act y c) (CA.twist x)) +
          (CA.mul (CA.twist x) (MP.bimodB.act b z) +
            (ε i (j + k) * ε j k) • MP.bimodB.act (MP.bimodA.act z b) (CA.twist x)) +
          MP.bimodB.act (CB.twist a) (CA.mul y z) := by abel
    _ = CA.mul (CA.mul x y) (CA.twist z) +
          MP.bimodB.act (CB.mul a b) (CA.twist z) +
          ε (i + j) k • MP.bimodB.act (CB.twist c) (MP.bimodB.act a y) +
          (ε (i + j) k * ε i j) • MP.bimodB.act (CB.twist c) (MP.bimodB.act b x) +
          ε (i + j) k • MP.bimodB.act (CB.twist c) (CA.mul x y) +
          (ε i j • CA.mul (MP.bimodB.act b x) (CA.twist z) +
            MP.bimodB.act (MP.bimodA.act x b) (CA.twist z)) +
          (CA.mul (MP.bimodB.act a y) (CA.twist z) +
            ε i j • MP.bimodB.act (MP.bimodA.act y a) (CA.twist z)) := by
      rw [hAA, hB1, hB2, hB3, hMP_xyc, hMP_xzb, hMP_zya]
    _ = _ := by abel

/-- The bicrossed product `A ⋈ B` on `A × B` of a matched pair of `ε`-commutative Hom-associative
color Hom-algebras. -/
noncomputable def bicrossedProduct [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {CA : CommHomAssociative R Γ A 𝒜 ε} {CB : CommHomAssociative R Γ B ℬ ε}
    (MP : MatchedPair CA CB) :
    CommHomAssociative R Γ (A × B) (prodGrading 𝒜 ℬ) ε where
  mul := commMatchedMul 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act
  twist := LinearMap.prodMap CA.twist CB.twist
  mul_even := isEvenBilinearMap_commMatchedMul 𝒜 ℬ ε CA.mul_even CB.mul_even
    MP.bimodA.act_even MP.bimodB.act_even
  twist_even := isEvenLinearMap_prodMap CA.twist_even CB.twist_even
  mul_comm {i j p q} hp hq := by
    rw [commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act hp hq,
      commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act hq hp]
    ext
    · dsimp
      simp only [smul_add, eps_smul_swap_smul]
      rw [← CA.mul_comm hp.1 hq.1]
      abel
    · dsimp
      simp only [smul_add, eps_smul_swap_smul]
      rw [← CB.mul_comm hp.2 hq.2]
      abel
  hom_assoc {i j k p q r} hp hq hr := by
    have hmul := isEvenBilinearMap_commMatchedMul 𝒜 ℬ ε CA.mul_even CB.mul_even
      MP.bimodA.act_even MP.bimodB.act_even
    have htp : LinearMap.prodMap CA.twist CB.twist p ∈ prodGrading 𝒜 ℬ i :=
      isEvenLinearMap_prodMap CA.twist_even CB.twist_even hp
    have htr : LinearMap.prodMap CA.twist CB.twist r ∈ prodGrading 𝒜 ℬ k :=
      isEvenLinearMap_prodMap CA.twist_even CB.twist_even hr
    have hpq := hmul hp hq
    have hqr := hmul hq hr
    rw [commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act htp hqr,
      commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act hpq htr,
      commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act hp hq,
      commMatchedMul_of_mem 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act hq hr]
    ext
    · exact bicrossed_assoc_fst MP hp.1 hq.1 hr.1 hp.2 hq.2 hr.2
    · exact bicrossed_assoc_fst MP.swap hp.2 hq.2 hr.2 hp.1 hq.1 hr.1

/-- Multiplication in `CommHomAssociative.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_mul [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {CA : CommHomAssociative R Γ A 𝒜 ε} {CB : CommHomAssociative R Γ B ℬ ε}
    (MP : MatchedPair CA CB) :
    (bicrossedProduct MP).mul =
      commMatchedMul 𝒜 ℬ ε CA.mul CB.mul MP.bimodA.act MP.bimodB.act := by rfl

/-- Twisting map of `CommHomAssociative.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_twist [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {CA : CommHomAssociative R Γ A 𝒜 ε} {CB : CommHomAssociative R Γ B ℬ ε}
    (MP : MatchedPair CA CB) :
    (bicrossedProduct MP).twist = LinearMap.prodMap CA.twist CB.twist := by rfl

end MatchedPair

end CommHomAssociative

/-! ### 2. Matched pairs of Hom-Novikov color Hom-algebras -/

namespace HomNovikov

section MatchedPair

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}

/-- A matched pair of Hom-Novikov color Hom-algebras `NA` and `NB` consists of mutual bimodule
structures `(lA, rA, β, B)` of `NA` and `(lB, rB, α, A)` of `NB` satisfying the left-symmetry
compatibility conditions (`symB1`, `symB2`, `symA1`, `symA2`) and the right-commutativity
compatibility conditions (`rcommB1`, `rcommB2`, `rcommA1`, `rcommA2`). -/
@[ext]
structure MatchedPair (NA : HomNovikov R Γ A 𝒜 ε) (NB : HomNovikov R Γ B ℬ ε) where
  /-- Bimodule structure of `NA` on `B`. -/
  bimodA : Bimodule ℬ NA
  /-- Bimodule structure of `NB` on `A`. -/
  bimodB : Bimodule 𝒜 NB
  /-- Twist compatibility on `B`: `bimodA.twist = NB.twist`. -/
  twistA_eq : bimodA.twist = NB.twist
  /-- Twist compatibility on `A`: `bimodB.twist = NA.twist`. -/
  twistB_eq : bimodB.twist = NA.twist
  /-- First left-symmetry compatibility condition on `B` for `(a, b, x)`. -/
  symB1 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    bimodA.rAct (NA.twist x) (NB.mul a b) - NB.mul (NB.twist a) (bimodA.rAct x b) -
        bimodA.rAct (bimodB.lAct b x) (NB.twist a) =
      ε j k • (bimodA.rAct (NA.twist x) (NB.mul b a) - NB.mul (NB.twist b) (bimodA.rAct x a) -
        bimodA.rAct (bimodB.lAct a x) (NB.twist b))
  /-- Second left-symmetry compatibility condition on `B` for `(a, x, b)`. -/
  symB2 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    NB.mul (bimodA.rAct x a) (NB.twist b) + bimodA.lAct (bimodB.lAct a x) (NB.twist b) -
        NB.mul (NB.twist a) (bimodA.lAct x b) - bimodA.rAct (bimodB.rAct b x) (NB.twist a) =
      ε j i • (NB.mul (bimodA.lAct x a) (NB.twist b) + bimodA.lAct (bimodB.rAct a x) (NB.twist b) -
        bimodA.lAct (NA.twist x) (NB.mul a b))
  /-- First right-commutativity compatibility condition on `B` for `(a, b, x)` vs `(a, x, b)`. -/
  rcommB1 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    bimodA.rAct (NA.twist x) (NB.mul a b) =
      ε k i • (NB.mul (bimodA.rAct x a) (NB.twist b) + bimodA.lAct (bimodB.lAct a x) (NB.twist b))
  /-- Second right-commutativity compatibility condition on `B` for `(x, a, b)` vs `(x, b, a)`. -/
  rcommB2 : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    NB.mul (bimodA.lAct x a) (NB.twist b) + bimodA.lAct (bimodB.rAct a x) (NB.twist b) =
      ε j k • (NB.mul (bimodA.lAct x b) (NB.twist a) + bimodA.lAct (bimodB.rAct b x) (NB.twist a))
  /-- First left-symmetry compatibility condition on `A` for `(x, y, a)`. -/
  symA1 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    bimodB.rAct (NB.twist a) (NA.mul x y) - NA.mul (NA.twist x) (bimodB.rAct a y) -
        bimodB.rAct (bimodA.lAct y a) (NA.twist x) =
      ε i j • (bimodB.rAct (NB.twist a) (NA.mul y x) - NA.mul (NA.twist y) (bimodB.rAct a x) -
        bimodB.rAct (bimodA.lAct x a) (NA.twist y))
  /-- Second left-symmetry compatibility condition on `A` for `(x, a, y)`. -/
  symA2 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    NA.mul (bimodB.rAct a x) (NA.twist y) + bimodB.lAct (bimodA.lAct x a) (NA.twist y) -
        NA.mul (NA.twist x) (bimodB.lAct a y) - bimodB.rAct (bimodA.rAct y a) (NA.twist x) =
      ε i k • (NA.mul (bimodB.lAct a x) (NA.twist y) + bimodB.lAct (bimodA.rAct x a) (NA.twist y) -
        bimodB.lAct (NB.twist a) (NA.mul x y))
  /-- First right-commutativity compatibility condition on `A` for `(x, y, a)` vs `(x, a, y)`. -/
  rcommA1 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    bimodB.rAct (NB.twist a) (NA.mul x y) =
      ε j k • (NA.mul (bimodB.rAct a x) (NA.twist y) + bimodB.lAct (bimodA.lAct x a) (NA.twist y))
  /-- Second right-commutativity compatibility condition on `A` for `(a, x, y)` vs `(a, y, x)`. -/
  rcommA2 : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    NA.mul (bimodB.lAct a x) (NA.twist y) + bimodB.lAct (bimodA.rAct x a) (NA.twist y) =
      ε i j • (NA.mul (bimodB.lAct a y) (NA.twist x) + bimodB.lAct (bimodA.rAct y a) (NA.twist x))

/-- Symmetry of `HomNovikov.MatchedPair`: swapping `A` and `B`. -/
def MatchedPair.swap {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) : MatchedPair NB NA where
  bimodA := MP.bimodB
  bimodB := MP.bimodA
  twistA_eq := MP.twistB_eq
  twistB_eq := MP.twistA_eq
  symB1 {_ _ _ _ _ _} ha hx hy := MP.symA1 hx hy ha
  symB2 {_ _ _ _ _ _} ha hx hy := MP.symA2 hx hy ha
  rcommB1 {_ _ _ _ _ _} ha hx hy := MP.rcommA1 hx hy ha
  rcommB2 {_ _ _ _ _ _} ha hx hy := MP.rcommA2 hx hy ha
  symA1 {_ _ _ _ _ _} ha hb hx := MP.symB1 hx ha hb
  symA2 {_ _ _ _ _ _} ha hb hx := MP.symB2 hx ha hb
  rcommA1 {_ _ _ _ _ _} ha hb hx := MP.rcommB1 hx ha hb
  rcommA2 {_ _ _ _ _ _} ha hb hx := MP.rcommB2 hx ha hb

/-- First bimodule of `MP.swap` coincides with `MP.bimodB`. -/
@[simp]
theorem MatchedPair.swap_bimodA {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) :
    MP.swap.bimodA = MP.bimodB := by rfl

/-- Second bimodule of `MP.swap` coincides with `MP.bimodA`. -/
@[simp]
theorem MatchedPair.swap_bimodB {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) :
    MP.swap.bimodB = MP.bimodA := by rfl

/-- Helper proving the `A`-component of left-symmetry for `bicrossedProduct`. -/
private lemma bicrossed_left_symm_fst [IsSkewInvolutiveBicharacter ε]
    {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε} (MP : MatchedPair NA NB)
    {i j k : Γ} {x y z : A} {a b c : B}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k)
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ k) :
    (NA.mul (NA.mul x y + MP.bimodB.lAct a y + MP.bimodB.rAct b x) (NA.twist z) +
          MP.bimodB.lAct (NB.mul a b + MP.bimodA.lAct x b + MP.bimodA.rAct y a) (NA.twist z) +
          MP.bimodB.rAct (NB.twist c) (NA.mul x y + MP.bimodB.lAct a y + MP.bimodB.rAct b x)) -
        (NA.mul (NA.twist x) (NA.mul y z + MP.bimodB.lAct b z + MP.bimodB.rAct c y) +
          MP.bimodB.lAct (NB.twist a) (NA.mul y z + MP.bimodB.lAct b z + MP.bimodB.rAct c y) +
          MP.bimodB.rAct (NB.mul b c + MP.bimodA.lAct y c + MP.bimodA.rAct z b) (NA.twist x)) =
      ε i j • ((NA.mul (NA.mul y x + MP.bimodB.lAct b x + MP.bimodB.rAct a y) (NA.twist z) +
          MP.bimodB.lAct (NB.mul b a + MP.bimodA.lAct y a + MP.bimodA.rAct x b) (NA.twist z) +
          MP.bimodB.rAct (NB.twist c)
            (NA.mul y x + MP.bimodB.lAct b x + MP.bimodB.rAct a y)) -
        (NA.mul (NA.twist y) (NA.mul x z + MP.bimodB.lAct a z + MP.bimodB.rAct c x) +
          MP.bimodB.lAct (NB.twist b) (NA.mul x z + MP.bimodB.lAct a z + MP.bimodB.rAct c x) +
          MP.bimodB.rAct (NB.mul a c + MP.bimodA.lAct x c + MP.bimodA.rAct z a)
            (NA.twist y))) := by
  have htB : MP.bimodB.twist = NA.twist := MP.twistB_eq
  simp only [map_add, LinearMap.add_apply, smul_add, smul_sub]
  have h1 := sub_eq_zero.mpr (NA.left_symm hx hy hz)
  have h2 : MP.bimodB.lAct (NB.mul a b) (NA.twist z) -
        MP.bimodB.lAct (NB.twist a) (MP.bimodB.lAct b z) -
      (ε i j • MP.bimodB.lAct (NB.mul b a) (NA.twist z) -
        ε i j • MP.bimodB.lAct (NB.twist b) (MP.bimodB.lAct a z)) = 0 := by
    rw [← htB]
    have hs := MP.bimodB.cond1 ha hb hz
    rw [smul_sub] at hs
    exact sub_eq_zero.mpr hs
  have h3 : MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct a y) -
        MP.bimodB.lAct (NB.twist a) (MP.bimodB.rAct c y) -
      (ε i j • MP.bimodB.rAct (NB.twist c) (MP.bimodB.rAct a y) -
        ε i j • MP.bimodB.rAct (NB.mul a c) (NA.twist y)) = 0 := by
    rw [← htB]
    have hs := MP.bimodB.cond2 ha hc hy
    rw [smul_sub] at hs
    exact sub_eq_zero.mpr hs
  have h4 : MP.bimodB.rAct (NB.twist c) (MP.bimodB.rAct b x) -
        MP.bimodB.rAct (NB.mul b c) (NA.twist x) -
      (ε i j • MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct b x) -
        ε i j • MP.bimodB.lAct (NB.twist b) (MP.bimodB.rAct c x)) = 0 := by
    rw [← htB]
    have hs := MP.bimodB.cond3 𝒜 hb hc hx
    rw [smul_sub] at hs
    exact sub_eq_zero.mpr hs
  have h5 := sub_eq_zero.mpr (MP.symA1 hx hy hc)
  have h6 := sub_eq_zero.mpr (MP.symA2 hx hz hb)
  have h7 : (NA.mul (MP.bimodB.lAct a y) (NA.twist z) +
        MP.bimodB.lAct (MP.bimodA.rAct y a) (NA.twist z) -
        MP.bimodB.lAct (NB.twist a) (NA.mul y z)) -
      ε i j • (NA.mul (MP.bimodB.rAct a y) (NA.twist z) +
        MP.bimodB.lAct (MP.bimodA.lAct y a) (NA.twist z) -
        NA.mul (NA.twist y) (MP.bimodB.lAct a z) -
        MP.bimodB.rAct (MP.bimodA.rAct z a) (NA.twist y)) = 0 := by
    have hs := congrArg (fun v ↦ ε i j • v) (MP.symA2 hy hz ha)
    rw [eps_smul_swap_smul] at hs
    exact sub_eq_zero.mpr hs.symm
  simp only [smul_add, smul_sub] at h1 h5 h6 h7
  apply sub_eq_zero.mp
  calc
    _ = (NA.mul (NA.mul x y) (NA.twist z) - NA.mul (NA.twist x) (NA.mul y z) -
            (ε i j • NA.mul (NA.mul y x) (NA.twist z) -
              ε i j • NA.mul (NA.twist y) (NA.mul x z))) +
          (MP.bimodB.lAct (NB.mul a b) (NA.twist z) -
            MP.bimodB.lAct (NB.twist a) (MP.bimodB.lAct b z) -
            (ε i j • MP.bimodB.lAct (NB.mul b a) (NA.twist z) -
              ε i j • MP.bimodB.lAct (NB.twist b) (MP.bimodB.lAct a z))) +
          (MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct a y) -
            MP.bimodB.lAct (NB.twist a) (MP.bimodB.rAct c y) -
            (ε i j • MP.bimodB.rAct (NB.twist c) (MP.bimodB.rAct a y) -
              ε i j • MP.bimodB.rAct (NB.mul a c) (NA.twist y))) +
          (MP.bimodB.rAct (NB.twist c) (MP.bimodB.rAct b x) -
            MP.bimodB.rAct (NB.mul b c) (NA.twist x) -
            (ε i j • MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct b x) -
              ε i j • MP.bimodB.lAct (NB.twist b) (MP.bimodB.rAct c x))) +
          (MP.bimodB.rAct (NB.twist c) (NA.mul x y) -
            NA.mul (NA.twist x) (MP.bimodB.rAct c y) -
            MP.bimodB.rAct (MP.bimodA.lAct y c) (NA.twist x) -
            (ε i j • MP.bimodB.rAct (NB.twist c) (NA.mul y x) -
              ε i j • NA.mul (NA.twist y) (MP.bimodB.rAct c x) -
              ε i j • MP.bimodB.rAct (MP.bimodA.lAct x c) (NA.twist y))) +
          (NA.mul (MP.bimodB.rAct b x) (NA.twist z) +
            MP.bimodB.lAct (MP.bimodA.lAct x b) (NA.twist z) -
            NA.mul (NA.twist x) (MP.bimodB.lAct b z) -
            MP.bimodB.rAct (MP.bimodA.rAct z b) (NA.twist x) -
            (ε i j • NA.mul (MP.bimodB.lAct b x) (NA.twist z) +
              ε i j • MP.bimodB.lAct (MP.bimodA.rAct x b) (NA.twist z) -
              ε i j • MP.bimodB.lAct (NB.twist b) (NA.mul x z))) +
          (NA.mul (MP.bimodB.lAct a y) (NA.twist z) +
            MP.bimodB.lAct (MP.bimodA.rAct y a) (NA.twist z) -
            MP.bimodB.lAct (NB.twist a) (NA.mul y z) -
            (ε i j • NA.mul (MP.bimodB.rAct a y) (NA.twist z) +
              ε i j • MP.bimodB.lAct (MP.bimodA.lAct y a) (NA.twist z) -
              ε i j • NA.mul (NA.twist y) (MP.bimodB.lAct a z) -
              ε i j • MP.bimodB.rAct (MP.bimodA.rAct z a) (NA.twist y))) := by abel
    _ = 0 := by rw [h1, h2, h3, h4, h5, h6, h7]; simp only [add_zero]

/-- Helper proving the `A`-component of right-commutativity for `bicrossedProduct`. -/
private lemma bicrossed_right_comm_fst [IsSkewInvolutiveBicharacter ε]
    {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε} (MP : MatchedPair NA NB)
    {i j k : Γ} {x y z : A} {a b c : B}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k)
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ k) :
    NA.mul (NA.mul x y + MP.bimodB.lAct a y + MP.bimodB.rAct b x) (NA.twist z) +
        MP.bimodB.lAct (NB.mul a b + MP.bimodA.lAct x b + MP.bimodA.rAct y a) (NA.twist z) +
        MP.bimodB.rAct (NB.twist c) (NA.mul x y + MP.bimodB.lAct a y + MP.bimodB.rAct b x) =
      ε j k • (NA.mul (NA.mul x z + MP.bimodB.lAct a z + MP.bimodB.rAct c x) (NA.twist y) +
        MP.bimodB.lAct (NB.mul a c + MP.bimodA.lAct x c + MP.bimodA.rAct z a) (NA.twist y) +
        MP.bimodB.rAct (NB.twist b) (NA.mul x z + MP.bimodB.lAct a z + MP.bimodB.rAct c x)) := by
  have htB : MP.bimodB.twist = NA.twist := MP.twistB_eq
  simp only [map_add, LinearMap.add_apply, smul_add]
  have h1 := NA.right_comm hx hy hz
  have h2 : MP.bimodB.lAct (NB.mul a b) (NA.twist z) =
      ε j k • MP.bimodB.rAct (NB.twist b) (MP.bimodB.lAct a z) := by
    rw [← htB]; exact MP.bimodB.cond4 ha hb hz
  have h3 : MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct a y) =
      ε j k • MP.bimodB.lAct (NB.mul a c) (NA.twist y) := by
    rw [← htB]; exact MP.bimodB.cond5 𝒜 ha hc hy
  have h4 := MP.bimodB.cond6 hb hc hx
  have h5 := MP.rcommA1 hx hy hc
  have h6 : NA.mul (MP.bimodB.rAct b x) (NA.twist z) +
        MP.bimodB.lAct (MP.bimodA.lAct x b) (NA.twist z) =
      ε j k • MP.bimodB.rAct (NB.twist b) (NA.mul x z) := by
    have h := congrArg (fun v ↦ ε j k • v) (MP.rcommA1 hx hz hb)
    rw [eps_smul_swap_smul] at h
    exact h.symm
  have h7 := MP.rcommA2 hy hz ha
  simp only [smul_add] at h5 h7
  calc
    _ = NA.mul (NA.mul x y) (NA.twist z) +
          MP.bimodB.lAct (NB.mul a b) (NA.twist z) +
          MP.bimodB.rAct (NB.twist c) (MP.bimodB.lAct a y) +
          MP.bimodB.rAct (NB.twist c) (MP.bimodB.rAct b x) +
          MP.bimodB.rAct (NB.twist c) (NA.mul x y) +
          (NA.mul (MP.bimodB.rAct b x) (NA.twist z) +
            MP.bimodB.lAct (MP.bimodA.lAct x b) (NA.twist z)) +
          (NA.mul (MP.bimodB.lAct a y) (NA.twist z) +
            MP.bimodB.lAct (MP.bimodA.rAct y a) (NA.twist z)) := by abel
    _ = ε j k • NA.mul (NA.mul x z) (NA.twist y) +
          ε j k • MP.bimodB.rAct (NB.twist b) (MP.bimodB.lAct a z) +
          ε j k • MP.bimodB.lAct (NB.mul a c) (NA.twist y) +
          ε j k • MP.bimodB.rAct (NB.twist b) (MP.bimodB.rAct c x) +
          (ε j k • NA.mul (MP.bimodB.rAct c x) (NA.twist y) +
            ε j k • MP.bimodB.lAct (MP.bimodA.lAct x c) (NA.twist y)) +
          ε j k • MP.bimodB.rAct (NB.twist b) (NA.mul x z) +
          (ε j k • NA.mul (MP.bimodB.lAct a z) (NA.twist y) +
            ε j k • MP.bimodB.lAct (MP.bimodA.rAct z a) (NA.twist y)) := by
      rw [h1, h2, h3, h4, h5, h6, h7]
    _ = _ := by abel

/-- The bicrossed product `A ⋈ B` on `A × B` of a matched pair of Hom-Novikov color
Hom-algebras. -/
def bicrossedProduct [IsSkewInvolutiveBicharacter ε]
    {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) :
    HomNovikov R Γ (A × B) (prodGrading 𝒜 ℬ) ε where
  mul := novikovMatchedMul NA.mul NB.mul MP.bimodA.lAct MP.bimodA.rAct
    MP.bimodB.lAct MP.bimodB.rAct
  twist := LinearMap.prodMap NA.twist NB.twist
  mul_even := isEvenBilinearMap_novikovMatchedMul NA.mul_even NB.mul_even
    MP.bimodA.lAct_even MP.bimodA.rAct_even MP.bimodB.lAct_even MP.bimodB.rAct_even
  twist_even := isEvenLinearMap_prodMap NA.twist_even NB.twist_even
  left_symm {i j k p q r} hp hq hr := by
    simp only [novikovMatchedMul_apply]
    ext
    · exact bicrossed_left_symm_fst MP hp.1 hq.1 hr.1 hp.2 hq.2 hr.2
    · exact bicrossed_left_symm_fst MP.swap hp.2 hq.2 hr.2 hp.1 hq.1 hr.1
  right_comm {i j k p q r} hp hq hr := by
    simp only [novikovMatchedMul_apply]
    ext
    · exact bicrossed_right_comm_fst MP hp.1 hq.1 hr.1 hp.2 hq.2 hr.2
    · exact bicrossed_right_comm_fst MP.swap hp.2 hq.2 hr.2 hp.1 hq.1 hr.1

/-- Multiplication in `HomNovikov.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_mul [IsSkewInvolutiveBicharacter ε]
    {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) :
    (bicrossedProduct MP).mul = novikovMatchedMul NA.mul NB.mul MP.bimodA.lAct MP.bimodA.rAct
      MP.bimodB.lAct MP.bimodB.rAct := by rfl

/-- Twisting map of `HomNovikov.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_twist [IsSkewInvolutiveBicharacter ε]
    {NA : HomNovikov R Γ A 𝒜 ε} {NB : HomNovikov R Γ B ℬ ε}
    (MP : MatchedPair NA NB) :
    (bicrossedProduct MP).twist = LinearMap.prodMap NA.twist NB.twist := by rfl

end MatchedPair

end HomNovikov

/-! ### 3. Matched pairs of Hom-Lie color Hom-algebras -/

namespace HomLie

section MatchedPair

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup Γ]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {ε : Γ → Γ → Rˣ}

/-- A matched pair of Hom-Lie color Hom-algebras `LA` and `LB` consists of mutual representations
`(ρA, β, B)` of `LA` and `(ρB, α, A)` of `LB` satisfying the two matched-pair Hom-Jacobi
compatibility identities (`condB` and `condA`). -/
@[ext]
structure MatchedPair (LA : HomLie R Γ A 𝒜 ε) (LB : HomLie R Γ B ℬ ε) where
  /-- Representation of `LA` on `B`. -/
  repA : Representation ℬ LA
  /-- Representation of `LB` on `A`. -/
  repB : Representation 𝒜 LB
  /-- Twist compatibility on `B`: `repA.twist = LB.twist`. -/
  twistA_eq : repA.twist = LB.twist
  /-- Twist compatibility on `A`: `repB.twist = LA.twist`. -/
  twistB_eq : repB.twist = LA.twist
  /-- Matched-pair Hom-Jacobi compatibility condition on `B`. -/
  condB : ∀ ⦃i j k : Γ⦄ ⦃x : A⦄ ⦃a b : B⦄, x ∈ 𝒜 i → a ∈ ℬ j → b ∈ ℬ k →
    ε i j • (repA.act (repB.act a x) (LB.twist b) - LB.bracket (LB.twist a) (repA.act x b)) +
        ε (j + i) k • (LB.bracket (LB.twist b) (repA.act x a) -
          repA.act (repB.act b x) (LB.twist a)) +
        repA.act (LA.twist x) (LB.bracket a b) = 0
  /-- Matched-pair Hom-Jacobi compatibility condition on `A`. -/
  condA : ∀ ⦃i j k : Γ⦄ ⦃x y : A⦄ ⦃a : B⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → a ∈ ℬ k →
    ε k i • (repB.act (repA.act x a) (LA.twist y) - LA.bracket (LA.twist x) (repB.act a y)) +
        ε (i + k) j • (LA.bracket (LA.twist y) (repB.act a x) -
          repB.act (repA.act y a) (LA.twist x)) +
        repB.act (LB.twist a) (LA.bracket x y) = 0

/-- Symmetry of `HomLie.MatchedPair`: swapping `A` and `B`. -/
def MatchedPair.swap {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε}
    (MP : MatchedPair LA LB) : MatchedPair LB LA where
  repA := MP.repB
  repB := MP.repA
  twistA_eq := MP.twistB_eq
  twistB_eq := MP.twistA_eq
  condB {_ _ _ _ _ _} ha hx hy := MP.condA hx hy ha
  condA {_ _ _ _ _ _} ha hb hx := MP.condB hx ha hb

/-- First representation of `MP.swap` coincides with `MP.repB`. -/
@[simp]
theorem MatchedPair.swap_repA {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε}
    (MP : MatchedPair LA LB) :
    MP.swap.repA = MP.repB := by rfl

/-- Second representation of `MP.swap` coincides with `MP.repA`. -/
@[simp]
theorem MatchedPair.swap_repB {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε}
    (MP : MatchedPair LA LB) :
    MP.swap.repB = MP.repA := by rfl

/-- Helper rewriting a single mixed-term matched-pair Hom-Jacobi sum on `A`. -/
private lemma bicrossed_jacobi_mix [IsSkewInvolutiveBicharacter ε]
    {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε} (MP : MatchedPair LA LB)
    {p q r : Γ} {u v : A} {w : B} (hu : u ∈ 𝒜 p) (hv : v ∈ 𝒜 q) (hw : w ∈ ℬ r) :
    ε q r • MP.repB.act (LB.twist w) (LA.bracket u v) +
        ((ε q r * ε r p) • MP.repB.act (MP.repA.act u w) (LA.twist v) -
          (ε q r * ε r p) • LA.bracket (LA.twist u) (MP.repB.act w v)) +
        (ε p q • LA.bracket (LA.twist v) (MP.repB.act w u) -
          ε p q • MP.repB.act (MP.repA.act v w) (LA.twist u)) = 0 := by
  have h := congrArg (fun z ↦ ε q r • z) (MP.condA hu hv hw)
  simp only [smul_add, smul_zero, smul_smul, eps_add_left] at h
  have e : ε q r * (ε p q * ε r q) = ε p q := by
    calc
      ε q r * (ε p q * ε r q) = (ε q r * ε r q) * ε p q := by ac_rfl
      _ = 1 * ε p q := by rw [eps_mul_swap]
      _ = ε p q := one_mul _
  rw [e] at h
  simp only [smul_sub] at h
  rw [← h]
  abel

/-- Helper proving the `A`-component of the cyclic `ε`-Hom-Jacobi identity in `bicrossedProduct`. -/
private lemma bicrossed_jacobi_fst [IsSkewInvolutiveBicharacter ε]
    {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε} (MP : MatchedPair LA LB)
    {i j k : Γ} {x y z : A} {a b c : B}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k)
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ k) :
    ε k i • (LA.bracket (LA.twist x)
            (LA.bracket y z + MP.repB.act b z - ε j k • MP.repB.act c y) +
          MP.repB.act (LB.twist a)
            (LA.bracket y z + MP.repB.act b z - ε j k • MP.repB.act c y) -
          ε i (j + k) • MP.repB.act (LB.bracket b c + MP.repA.act y c - ε j k • MP.repA.act z b)
            (LA.twist x)) +
        ε i j • (LA.bracket (LA.twist y)
            (LA.bracket z x + MP.repB.act c x - ε k i • MP.repB.act a z) +
          MP.repB.act (LB.twist b)
            (LA.bracket z x + MP.repB.act c x - ε k i • MP.repB.act a z) -
          ε j (k + i) • MP.repB.act (LB.bracket c a + MP.repA.act z a - ε k i • MP.repA.act x c)
            (LA.twist y)) +
        ε j k • (LA.bracket (LA.twist z)
            (LA.bracket x y + MP.repB.act a y - ε i j • MP.repB.act b x) +
          MP.repB.act (LB.twist c)
            (LA.bracket x y + MP.repB.act a y - ε i j • MP.repB.act b x) -
          ε k (i + j) • MP.repB.act (LB.bracket a b + MP.repA.act x b - ε i j • MP.repA.act y a)
            (LA.twist z)) = 0 := by
  have htB : MP.repB.twist = LA.twist := MP.twistB_eq
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_add, smul_sub, smul_smul, eps_add_right]
  have hc1 : ∀ p q r : Γ, ε r p * (ε p q * ε p r) = ε p q := fun p q r ↦ by
    rw [← mul_assoc, mul_right_comm, eps_mul_swap, one_mul]
  have hc2 : ∀ (p q r : Γ) (d : Rˣ), ε r p * (ε p q * ε p r * d) = ε p q * d := fun p q r d ↦ by
    rw [← mul_assoc, hc1]
  rw [hc1 i j k, hc2 i j k (ε j k), hc1 j k i, hc2 j k i (ε k i), hc1 k i j, hc2 k i j (ε i j)]
  have hJ := LA.hom_jacobi hx hy hz
  have hR : ∀ ⦃p q r : Γ⦄ ⦃u v : B⦄ ⦃w : A⦄, u ∈ ℬ p → v ∈ ℬ q → w ∈ 𝒜 r →
      ε r p • MP.repB.act (LB.bracket u v) (LA.twist w) =
        ε r p • MP.repB.act (LB.twist u) (MP.repB.act v w) -
          (ε r p * ε p q) • MP.repB.act (LB.twist v) (MP.repB.act u w) := by
    intro p q r u v w hu hv hw
    rw [← htB, MP.repB.act_bracket hu hv hw, smul_sub, smul_smul]
  have hM1 := bicrossed_jacobi_mix MP hy hz ha
  have hM2 := bicrossed_jacobi_mix MP hz hx hb
  have hM3 := bicrossed_jacobi_mix MP hx hy hc
  rw [hR hb hc hx, hR hc ha hy, hR ha hb hz]
  have m1 : ε k i * ε j k = ε j k * ε k i := mul_comm _ _
  have m2 : ε i j * ε k i = ε k i * ε i j := mul_comm _ _
  have m3 : ε j k * ε i j = ε i j * ε j k := mul_comm _ _
  rw [m1, m2, m3]
  calc
    _ = (ε k i • LA.bracket (LA.twist x) (LA.bracket y z) +
            ε i j • LA.bracket (LA.twist y) (LA.bracket z x) +
            ε j k • LA.bracket (LA.twist z) (LA.bracket x y)) +
          (ε k i • MP.repB.act (LB.twist a) (LA.bracket y z) +
            ((ε k i * ε i j) • MP.repB.act (MP.repA.act y a) (LA.twist z) -
              (ε k i * ε i j) • LA.bracket (LA.twist y) (MP.repB.act a z)) +
            (ε j k • LA.bracket (LA.twist z) (MP.repB.act a y) -
              ε j k • MP.repB.act (MP.repA.act z a) (LA.twist y))) +
          (ε i j • MP.repB.act (LB.twist b) (LA.bracket z x) +
            ((ε i j * ε j k) • MP.repB.act (MP.repA.act z b) (LA.twist x) -
              (ε i j * ε j k) • LA.bracket (LA.twist z) (MP.repB.act b x)) +
            (ε k i • LA.bracket (LA.twist x) (MP.repB.act b z) -
              ε k i • MP.repB.act (MP.repA.act x b) (LA.twist z))) +
          (ε j k • MP.repB.act (LB.twist c) (LA.bracket x y) +
            ((ε j k * ε k i) • MP.repB.act (MP.repA.act x c) (LA.twist y) -
              (ε j k * ε k i) • LA.bracket (LA.twist x) (MP.repB.act c y)) +
            (ε i j • LA.bracket (LA.twist y) (MP.repB.act c x) -
              ε i j • MP.repB.act (MP.repA.act y c) (LA.twist x))) := by abel
    _ = 0 := by rw [hJ, hM1, hM2, hM3]; simp only [add_zero]

/-- The bicrossed product `A ⋈ B` on `A × B` of a matched pair of Hom-Lie color Hom-algebras. -/
noncomputable def bicrossedProduct [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε} (MP : MatchedPair LA LB) :
    HomLie R Γ (A × B) (prodGrading 𝒜 ℬ) ε where
  bracket := lieMatchedBracket 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act
  twist := LinearMap.prodMap LA.twist LB.twist
  bracket_even := isEvenBilinearMap_lieMatchedBracket 𝒜 ℬ ε LA.bracket_even LB.bracket_even
    MP.repA.act_even MP.repB.act_even
  twist_even := isEvenLinearMap_prodMap LA.twist_even LB.twist_even
  bracket_skew {i j p q} hp hq := by
    rw [lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act hp hq,
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act hq hp]
    ext
    · dsimp
      simp only [smul_add, smul_sub, eps_smul_swap_smul]
      rw [LA.bracket_skew hp.1 hq.1]
      abel
    · dsimp
      simp only [smul_add, smul_sub, eps_smul_swap_smul]
      rw [LB.bracket_skew hp.2 hq.2]
      abel
  hom_jacobi {i j k p q r} hp hq hr := by
    have hbr := isEvenBilinearMap_lieMatchedBracket 𝒜 ℬ ε LA.bracket_even LB.bracket_even
      MP.repA.act_even MP.repB.act_even
    have htp := isEvenLinearMap_prodMap LA.twist_even LB.twist_even hp
    have htq := isEvenLinearMap_prodMap LA.twist_even LB.twist_even hq
    have htr := isEvenLinearMap_prodMap LA.twist_even LB.twist_even hr
    rw [lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act htp
        (hbr hq hr),
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act htq
        (hbr hr hp),
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act htr
        (hbr hp hq),
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act hq hr,
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act hr hp,
      lieMatchedBracket_of_mem 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act hp hq]
    ext
    · exact bicrossed_jacobi_fst MP hp.1 hq.1 hr.1 hp.2 hq.2 hr.2
    · exact bicrossed_jacobi_fst MP.swap hp.2 hq.2 hr.2 hp.1 hq.1 hr.1

/-- Bracket in `HomLie.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_bracket [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε} (MP : MatchedPair LA LB) :
    (bicrossedProduct MP).bracket =
      lieMatchedBracket 𝒜 ℬ ε LA.bracket LB.bracket MP.repA.act MP.repB.act := by rfl

/-- Twisting map of `HomLie.bicrossedProduct`. -/
@[simp]
theorem bicrossedProduct_twist [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] [IsSkewInvolutiveBicharacter ε]
    {LA : HomLie R Γ A 𝒜 ε} {LB : HomLie R Γ B ℬ ε} (MP : MatchedPair LA LB) :
    (bicrossedProduct MP).twist = LinearMap.prodMap LA.twist LB.twist := by rfl

end MatchedPair

end HomLie

end PaperLib.ColorHom
