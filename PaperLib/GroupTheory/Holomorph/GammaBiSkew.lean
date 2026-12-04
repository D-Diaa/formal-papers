module

public import PaperLib.GroupTheory.Holomorph.GammaFunction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Relative Commutators, Bi-Skew Braces, and Normal Regular Subgroups

Let $G$ be a group. Continuing `PaperLib.GroupTheory.Holomorph.GammaFunction`, we study
automorphism commutators `[g, α] = g⁻¹ * α g` (`Holomorph.gammaCommutator`) and characterizations
of bi-skew braces and normal regular subgroups of `Holomorph.rightHolomorph G`, matching the
left-composition convention of `MulAut G` and `Equiv.Perm G` under standard Lean axioms.

This module develops:
1. Automorphism commutators `Holomorph.gammaCommutator`, relative commutator sets
   `Holomorph.gammaCommutatorSet`, and the finite-subgroup two-out-of-three theorem of
   Campedel--Caranti--Del Corso (`Holomorph.gamma_morphism_ker_tfae_of_finite`) relating
   commutator vanishing, anti-homomorphisms, and `Holomorph.IsRelativeGammaFun`.
2. Sevenfold equivalence criteria for when the induced skew right brace `GammaSkewRightBrace γ`
   is a bi-skew brace (`SkewRightBrace.IsBiSkewBrace`, following Caranti and
   Campedel--Caranti--Del Corso), together with the fivefold equivalence characterizing normality
   of `Holomorph.regularSubgroupOfGamma γ hγ` inside `Holomorph.rightHolomorph G`.
3. Non-vacuity and separation witnesses on `Multiplicative (ZMod 4)`, `Multiplicative (ZMod 8)`,
   and `Multiplicative (ZMod 9)`.

## Main declarations

- `Holomorph.gammaCommutator`, `Holomorph.gammaCommutator_def`, `Holomorph.gammaCommutator_apply`,
  `Holomorph.gammaCommutatorSet`, `Holomorph.gammaCommutatorSet_def`,
  `Holomorph.mem_gammaCommutatorSet_iff`.
- `Holomorph.gamma_morphism_ker_relGammaEq_of_killsComm_of_antiHom`,
  `Holomorph.gamma_morphism_ker_killsComm_of_antiHom_of_relGammaEq`,
  `Holomorph.gamma_morphism_ker_antiHom_of_killsComm_of_relGammaEq`,
  `Holomorph.gamma_morphism_ker_tfae_of_finite`.
- `Holomorph.isGammaFunEq_and_hom_tfae`, `Holomorph.isBiSkewBrace_gammaSkewRightBrace_tfae`,
  `Holomorph.normal_regularSubgroupOfGamma_tfae`,
  `Holomorph.isBiSkewBrace_of_normal_regularSubgroupOfGamma`,
  `Holomorph.isGammaFunEq_and_conj_iff_hom_and_conj`.
- `Holomorph.exists_nontrivial_normal_biSkew_zmod_four`,
  `Holomorph.exists_gammaFun_not_isBiSkewBrace_zmod_eight`,
  `Holomorph.exists_isBiSkewBrace_not_normal_zmod_nine`.
-/

public section

/-! ### 1. Relative commutators and the two-out-of-three theorem -/

namespace Holomorph

open SkewBrace

section GammaMorphismKer

variable {G : Type*} [Group G]

/-- Automorphism commutator `[g, α] = g⁻¹ * α g`. -/
def gammaCommutator (g : G) (α : MulAut G) : G := g⁻¹ * α g

/-- Definitional unfolding of `Holomorph.gammaCommutator`. -/
theorem gammaCommutator_def (g : G) (α : MulAut G) :
    gammaCommutator g α = g⁻¹ * α g := by rfl

/-- Evaluation of `Holomorph.gammaCommutator`. -/
@[simp, grind =]
theorem gammaCommutator_apply (g : G) (α : MulAut G) :
    gammaCommutator g α = g⁻¹ * α g := by rfl

/-- Generating set `{[a, γ b] | a, b ∈ A}` of the relative commutator `[A, γ(A)]`. -/
def gammaCommutatorSet (A : Subgroup G) (γ : A → MulAut G) : Set G :=
  {x : G | ∃ a b : A, x = gammaCommutator a.1 (γ b)}

/-- Definitional unfolding of `Holomorph.gammaCommutatorSet`. -/
theorem gammaCommutatorSet_def (A : Subgroup G) (γ : A → MulAut G) :
    gammaCommutatorSet A γ = {x : G | ∃ a b : A, x = gammaCommutator a.1 (γ b)} := by rfl

/-- Membership characterization for `Holomorph.gammaCommutatorSet`. -/
@[simp, grind =]
theorem mem_gammaCommutatorSet_iff {A : Subgroup G} {γ : A → MulAut G} {x : G} :
    x ∈ gammaCommutatorSet A γ ↔ ∃ a b : A, x = gammaCommutator a.1 (γ b) := Iff.rfl

private theorem mul_gammaCommutator_mul {A : Subgroup G} {γ : A → MulAut G}
    (hinv : ∀ a b : A, γ b a.1 ∈ A) (a b : A) :
    let hcomm : gammaCommutator a.1 (γ b) ∈ A := A.mul_mem (A.inv_mem a.2) (hinv a b)
    (a * ⟨gammaCommutator a.1 (γ b), hcomm⟩ * b : A).1 = γ b a.1 * b.1 := by
  simp [gammaCommutator_apply, mul_assoc]

/-- Campedel--Caranti--Del Corso two-out-of-three theorem: commutator annihilation and the
anti-homomorphism property imply `IsRelativeGammaFun A γ`. -/
theorem gamma_morphism_ker_relGammaEq_of_killsComm_of_antiHom {A : Subgroup G} {γ : A → MulAut G}
    (hinv : ∀ a b : A, γ b a.1 ∈ A)
    (hkills : ∀ (a b : A) (hmem : gammaCommutator a.1 (γ b) ∈ A),
      γ ⟨gammaCommutator a.1 (γ b), hmem⟩ = 1)
    (hanti : ∀ a b : A, γ (a * b) = γ b * γ a) :
    IsRelativeGammaFun A γ := by
  rw [isRelativeGammaFun_iff]
  refine ⟨hinv, fun a b hmem ↦ ?_⟩
  have hcomm : gammaCommutator a.1 (γ b) ∈ A := A.mul_mem (A.inv_mem a.2) (hinv a b)
  have heq : (⟨γ b a.1 * b.1, hmem⟩ : A) = a * ⟨gammaCommutator a.1 (γ b), hcomm⟩ * b :=
    Subtype.ext (mul_gammaCommutator_mul hinv a b).symm
  rw [heq, hanti _ b, hanti a _, hkills a b hcomm, one_mul]

/-- Campedel--Caranti--Del Corso two-out-of-three theorem: the anti-homomorphism property and
`IsRelativeGammaFun A γ` imply commutator annihilation. -/
theorem gamma_morphism_ker_killsComm_of_antiHom_of_relGammaEq {A : Subgroup G} {γ : A → MulAut G}
    (hanti : ∀ a b : A, γ (a * b) = γ b * γ a) (hrel : IsRelativeGammaFun A γ) :
    ∀ (a b : A) (hmem : gammaCommutator a.1 (γ b) ∈ A),
      γ ⟨gammaCommutator a.1 (γ b), hmem⟩ = 1 := by
  rw [isRelativeGammaFun_iff] at hrel
  intro a b hmem
  have hmul : γ b a.1 * b.1 ∈ A := A.mul_mem (hrel.1 a b) b.2
  have heq : (⟨γ b a.1 * b.1, hmul⟩ : A) = a * ⟨gammaCommutator a.1 (γ b), hmem⟩ * b :=
    Subtype.ext (mul_gammaCommutator_mul hrel.1 a b).symm
  have h1 := hrel.2 a b hmul
  rw [heq, hanti _ b, hanti a _, ← mul_assoc] at h1
  have h2 : γ b * γ ⟨gammaCommutator a.1 (γ b), hmem⟩ = γ b :=
    mul_right_cancel (b := γ a) (by simpa [mul_assoc] using h1)
  exact mul_left_cancel (a := γ b) (by simpa using h2)

/-- Campedel--Caranti--Del Corso two-out-of-three theorem: commutator annihilation and
`IsRelativeGammaFun A γ` imply the anti-homomorphism property whenever each `γ b` maps `A` onto
`A`. -/
theorem gamma_morphism_ker_antiHom_of_killsComm_of_relGammaEq {A : Subgroup G} {γ : A → MulAut G}
    (hmap : ∀ b : A, A.map (γ b : G →* G) = A)
    (hkills : ∀ (a b : A) (hmem : gammaCommutator a.1 (γ b) ∈ A),
      γ ⟨gammaCommutator a.1 (γ b), hmem⟩ = 1)
    (hrel : IsRelativeGammaFun A γ) :
    ∀ a b : A, γ (a * b) = γ b * γ a := by
  rw [isRelativeGammaFun_iff] at hrel
  have hmul_ker : ∀ (z w : A), γ w = 1 → γ (z * w) = γ z := by
    intro z w hw
    have heq : (z * w : A) = ⟨γ w z.1 * w.1, A.mul_mem (hrel.1 z w) w.2⟩ :=
      Subtype.ext (by simp [hw])
    rw [heq, hrel.2 z w _, hw, one_mul]
  have hgamma_apply : ∀ (u b : A), γ ⟨γ b u.1, hrel.1 u b⟩ = γ u := by
    intro u b
    have hcomm : gammaCommutator u.1 (γ b) ∈ A := A.mul_mem (A.inv_mem u.2) (hrel.1 u b)
    have heq : (⟨γ b u.1, hrel.1 u b⟩ : A) = u * ⟨gammaCommutator u.1 (γ b), hcomm⟩ :=
      Subtype.ext (by simp [gammaCommutator_apply])
    rw [heq]
    exact hmul_ker u ⟨gammaCommutator u.1 (γ b), hcomm⟩ (hkills u b hcomm)
  intro a b
  have ha_map : a.1 ∈ A.map (γ b : G →* G) := (hmap b).symm ▸ a.2
  rcases Subgroup.mem_map.mp ha_map with ⟨u, hu, hua⟩
  have hua' : (γ b) u = a.1 := hua
  have hmem : γ b (⟨u, hu⟩ : A).1 * b.1 ∈ A := by rw [hua']; exact A.mul_mem a.2 b.2
  have heq : (a * b : A) = ⟨γ b (⟨u, hu⟩ : A).1 * b.1, hmem⟩ :=
    Subtype.ext (by simp [hua'])
  have ha_eq : a = ⟨γ b (⟨u, hu⟩ : A).1, hrel.1 ⟨u, hu⟩ b⟩ := Subtype.ext hua'.symm
  rw [heq, hrel.2 ⟨u, hu⟩ b hmem, ← hgamma_apply ⟨u, hu⟩ b, ← ha_eq]

/-- Finite-subgroup two-out-of-three theorem of Campedel--Caranti--Del Corso. -/
theorem gamma_morphism_ker_tfae_of_finite {A : Subgroup G} [Finite A] {γ : A → MulAut G}
    (hinv : ∀ a b : A, γ b a.1 ∈ A) :
    let killsComm := ∀ (a b : A) (hmem : gammaCommutator a.1 (γ b) ∈ A),
      γ ⟨gammaCommutator a.1 (γ b), hmem⟩ = 1
    let isAntiHom := ∀ a b : A, γ (a * b) = γ b * γ a
    let isRelGamma := IsRelativeGammaFun A γ
    (killsComm ∧ isAntiHom → isRelGamma) ∧
      (isAntiHom ∧ isRelGamma → killsComm) ∧
      (killsComm ∧ isRelGamma → isAntiHom) :=
  ⟨fun ⟨h1, h2⟩ ↦ gamma_morphism_ker_relGammaEq_of_killsComm_of_antiHom hinv h1 h2,
    fun ⟨h2, h3⟩ ↦ gamma_morphism_ker_killsComm_of_antiHom_of_relGammaEq h2 h3,
    fun ⟨h1, h3⟩ ↦ gamma_morphism_ker_antiHom_of_killsComm_of_relGammaEq
      (fun b ↦ A.map_eq_of_mem_of_finite (γ b) fun a ↦ hinv a b) h1 h3⟩

end GammaMorphismKer

/-! ### 2. Bi-skew braces and normal regular subgroups -/

section BiSkewAndNormal

variable {G : Type*} [Group G]

/-- Equivalence of five characterizations of homomorphic gamma functions without assuming
`IsGammaFunEq γ` a priori. -/
theorem isGammaFunEq_and_hom_tfae (γ : G → MulAut G) :
    List.TFAE
      [ IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y,
        IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x),
        ∀ x y : G, γ (x * y) = γ x * γ y ∧ γ ((γ y) x) = MulAut.conj (γ y) (γ x),
        IsGammaFunEq γ ∧ ∀ x y : G, γ (x⁻¹ * (invGamma γ y) x) = 1,
        IsGammaFunEq γ ∧ ∀ x y : G, γ (x⁻¹ * y⁻¹ * (γ y) x * y) = 1 ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hγ, hhom⟩
    refine ⟨hγ, fun x y ↦ ?_⟩
    rw [isGammaFunEq_iff] at hγ
    have heq := hγ x y; rw [hhom ((γ y) x) y] at heq; exact eq_mul_inv_of_mul_eq heq
  tfae_have 2 → 3 := by
    rintro ⟨hγ, hconj⟩ x y
    let instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
    rw [isGammaFunEq_iff] at hγ
    refine ⟨?_, hconj x y⟩
    let y' : GammaCircleGroup γ := (GammaCircleGroup.of y)⁻¹
    have hy' : γ y'.val = (γ y)⁻¹ := GammaCircleGroup.gamma_val_inv γ (GammaCircleGroup.of y)
    have hxy := hγ ((γ y'.val) x) y
    have hx : (γ y) ((γ y'.val) x) * y = x * y := by simp [hy']
    rw [hx, hconj x y'.val, hy'] at hxy
    simpa [MulAut.conj_apply, mul_assoc] using hxy
  tfae_have 3 → 1 := by
    intro h
    rw [isGammaFunEq_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ (h x y).1⟩
    rw [(h ((γ y) x) y).1, (h x y).2]; simp [MulAut.conj_apply]
  tfae_have 1 → 5 := by
    rintro ⟨hγ, hhom⟩
    refine ⟨hγ, fun x y ↦ ?_⟩
    have h1 : γ 1 = 1 := hγ.map_one
    rw [isGammaFunEq_iff] at hγ
    have hinv : ∀ z : G, γ z⁻¹ = (γ z)⁻¹ := fun z ↦
      eq_inv_of_mul_eq_one_right (by rw [← hhom z z⁻¹, mul_inv_cancel, h1])
    have hconj : γ ((γ y) x) = γ y * γ x * (γ y)⁻¹ :=
      eq_mul_inv_of_mul_eq (by rw [← hhom ((γ y) x) y, hγ x y])
    rw [hhom _ y, hhom _ ((γ y) x), hhom x⁻¹ y⁻¹, hinv x, hinv y, hconj]; group
  tfae_have 5 ↔ 4 := by
    refine and_congr Iff.rfl ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · simpa [invGamma_apply, MulAut.conj_apply, mul_assoc] using h x y⁻¹
    · simpa [invGamma_apply, MulAut.conj_apply, mul_assoc] using h x y⁻¹
  tfae_have 5 → 1 := by
    rintro ⟨hγ, hker⟩
    refine ⟨hγ, fun x y ↦ ?_⟩
    rw [isGammaFunEq_iff] at hγ
    let w := y⁻¹ * x⁻¹ * (γ x) y * x
    have hw : γ w = 1 := hker y x
    have hprod : (x * y) * w = (γ x) y * x := by simp only [w, mul_assoc]; group
    calc γ (x * y) = γ w * γ (x * y) := by rw [hw, one_mul]
      _ = γ ((γ w) (x * y) * w) := (hγ (x * y) w).symm
      _ = γ ((γ x) y * x) := by rw [hw, MulAut.one_apply, hprod]
      _ = γ x * γ y := hγ y x
  tfae_finish

/-- Equivalence of seven conditions characterizing when `GammaSkewRightBrace γ` is a bi-skew
brace. -/
theorem isBiSkewBrace_gammaSkewRightBrace_tfae (γ : G → MulAut G) [Fact (IsGammaFunEq γ)] :
    let hγ : IsGammaFunEq γ := Fact.out
    let N := regularSubgroupOfGamma γ hγ
    List.TFAE
      [ SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ),
        rightRegSubgroup G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)),
        IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y,
        IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x),
        ∀ x y : G, γ (x * y) = γ x * γ y ∧ γ ((γ y) x) = MulAut.conj (γ y) (γ x),
        IsGammaFunEq γ ∧ ∀ x y : G, γ (x⁻¹ * (invGamma γ y) x) = 1,
        IsGammaFunEq γ ∧ ∀ x y : G, γ (x⁻¹ * y⁻¹ * (γ y) x * y) = 1 ] := by
  have hγ : IsGammaFunEq γ := Fact.out
  let N := regularSubgroupOfGamma γ hγ
  have hsub := isGammaFunEq_and_hom_tfae γ
  have h13 : SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ) ↔
      IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y := by
    rw [SkewRightBrace.isBiSkewBrace_iff]
    refine ⟨fun hbi ↦ ⟨hγ, fun y z ↦ ?_⟩, fun ⟨_, hhom⟩ a b c ↦ ?_⟩
    · ext u
      let x := (γ z) u
      let ox : GammaSkewRightBrace γ := GammaSkewRightBrace.of x
      let oy : GammaSkewRightBrace γ := GammaSkewRightBrace.of y
      let oz : GammaSkewRightBrace γ := GammaSkewRightBrace.of z
      have heq := congrArg GammaSkewRightBrace.val (hbi ox oy oz)
      have hz : γ oz⁻¹.val = (γ z)⁻¹ := by
        simpa [oz] using GammaSkewRightBrace.gamma_val_inv γ oz
      have hleft : ((ox + oz) * oz⁻¹).val = u := by
        rw [GammaSkewRightBrace.val_mul, GammaSkewRightBrace.val_add, hz,
          GammaSkewRightBrace.val_inv]
        simp [ox, oz, x, map_mul, mul_assoc]
      have hlhs : (ox * oy + oz).val = (γ y) ((γ z) u) * (y * z) := by
        rw [GammaSkewRightBrace.val_add, GammaSkewRightBrace.val_mul]
        simp [ox, oy, oz, x, mul_assoc]
      have hrhs : (((ox + oz) * oz⁻¹) * (oy + oz)).val = (γ (y * z)) u * (y * z) := by
        rw [GammaSkewRightBrace.val_mul, hleft, GammaSkewRightBrace.val_add]
      rw [hlhs, hrhs] at heq
      exact (mul_right_cancel (b := y * z) heq).symm
    · apply GammaSkewRightBrace.ext
      have hc : γ c⁻¹.val = (γ c.val)⁻¹ := GammaSkewRightBrace.gamma_val_inv γ c
      have hleft : ((a + c) * c⁻¹).val = (γ c.val)⁻¹ a.val := by
        rw [GammaSkewRightBrace.val_mul, GammaSkewRightBrace.val_add, hc,
          GammaSkewRightBrace.val_inv, map_mul, mul_assoc, ← map_mul, mul_inv_cancel,
          map_one, mul_one]
      rw [GammaSkewRightBrace.val_add, GammaSkewRightBrace.val_mul,
        GammaSkewRightBrace.val_mul, hleft, GammaSkewRightBrace.val_add, hhom b.val c.val]
      simp [mul_assoc]
  have h24 : rightRegSubgroup G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)) →
      IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x) := by
    intro hnorm
    refine ⟨hγ, fun x y ↦ ?_⟩
    have hprod : Equiv.mulRight y⁻¹ * (γ y).affineMap y = MulAut.toPerm G (γ y) := by
      rw [← MulAut.affineMap_one_left y⁻¹, MulAut.affineMap_mul, one_mul, MulAut.one_apply,
        mul_inv_cancel, MulAut.affineMap_one_right]
    have htoPerm : MulAut.toPerm G (γ y) ∈ Subgroup.normalizer (N : Set (Equiv.Perm G)) := by
      rw [← hprod]
      exact (Subgroup.normalizer (N : Set (Equiv.Perm G))).mul_mem
        (hnorm (mulRight_mem_rightRegSubgroup y⁻¹))
        (Subgroup.le_normalizer (affineMap_mem_regularSubgroupOfGamma hγ y))
    rw [mem_normalizer_rightHolomorph_toPerm_iff (regularSubgroupOfGamma_le_rightHolomorph γ hγ)]
      at htoPerm
    exact ((affineMap_mem_regularSubgroupOfGamma_iff hγ _ _).mp
      ((htoPerm (γ x) x).mp (affineMap_mem_regularSubgroupOfGamma hγ x))).symm
  have h32 : (IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y) →
      rightRegSubgroup G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)) := by
    rintro ⟨_, hhom⟩
    rw [Subgroup.le_normalizer_iff]
    rintro _ hreg π hπ
    rcases mem_rightRegSubgroup_iff.mp hreg with ⟨h, rfl⟩
    rcases (mem_regularSubgroupOfGamma_iff hγ).mp hπ with ⟨g, rfl⟩
    rw [← MulAut.conj_apply, conj_mulRight_affineMap]
    refine (mem_regularSubgroupOfGamma_iff hγ).mpr ⟨(γ g) h⁻¹ * g * h, ?_⟩
    have hgamma : γ ((γ g) h⁻¹ * g * h) = γ g := by
      rw [hhom _ h, (isGammaFunEq_iff γ).mp hγ h⁻¹ g, mul_assoc, ← hhom h⁻¹ h, inv_mul_cancel,
        hγ.map_one, mul_one]
    rw [hgamma]
  tfae_have 1 ↔ 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 4 := h24
  tfae_have 3 ↔ 4 := hsub.out 1 2
  tfae_have 3 ↔ 5 := hsub.out 1 3
  tfae_have 3 ↔ 6 := hsub.out 1 4
  tfae_have 3 ↔ 7 := hsub.out 1 5
  tfae_finish

/-- Equivalence of five conditions characterizing when `regularSubgroupOfGamma γ hγ` is normal
in `rightHolomorph G`. -/
theorem normal_regularSubgroupOfGamma_tfae (γ : G → MulAut G) [Fact (IsGammaFunEq γ)] :
    let hγ : IsGammaFunEq γ := Fact.out
    let N := regularSubgroupOfGamma γ hγ
    List.TFAE
      [ ∀ (α : MulAut G) (a b : G),
          α (gammaCircleOp γ a b) = gammaCircleOp γ (α a) (α b),
        (N.subgroupOf (rightHolomorph G)).Normal,
        (MulAut.toPerm G).range ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)),
        IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x),
        (∀ x y : G, γ (x * y) = γ x * γ y) ∧
          ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x) ] := by
  have hγ : IsGammaFunEq γ := Fact.out
  let N := regularSubgroupOfGamma γ hγ
  have h14 : (∀ (α : MulAut G) (a b : G),
        α (gammaCircleOp γ a b) = gammaCircleOp γ (α a) (α b)) ↔
      (IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) := by
    refine ⟨fun h ↦ ⟨hγ, fun x α ↦ ?_⟩, fun ⟨_, hconj⟩ α a b ↦ ?_⟩
    · ext u
      have ha := h α (α.symm u) x
      simp only [gammaCircleOp_apply, map_mul, α.apply_symm_apply] at ha
      exact (mul_right_cancel ha).symm
    · simp only [gammaCircleOp_apply, map_mul, hconj b α, MulAut.conj_apply, MulAut.mul_apply,
        MulAut.inv_apply, α.symm_apply_apply]
  have h34 : ((MulAut.toPerm G).range ≤ Subgroup.normalizer (N : Set (Equiv.Perm G))) ↔
      (IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) := by
    refine ⟨fun hnorm ↦ ⟨hγ, fun x α ↦ ?_⟩, fun ⟨_, hconj⟩ ↦ ?_⟩
    · have hperm : MulAut.toPerm G α ∈ Subgroup.normalizer (N : Set (Equiv.Perm G)) :=
        hnorm ⟨α, rfl⟩
      rw [mem_normalizer_rightHolomorph_toPerm_iff
          (regularSubgroupOfGamma_le_rightHolomorph γ hγ)] at hperm
      exact ((affineMap_mem_regularSubgroupOfGamma_iff hγ _ _).mp
        ((hperm (γ x) x).mp (affineMap_mem_regularSubgroupOfGamma hγ x))).symm
    · rw [Subgroup.le_normalizer_iff]
      rintro _ ⟨α, rfl⟩ π hπ
      rcases (mem_regularSubgroupOfGamma_iff hγ).mp hπ with ⟨x, rfl⟩
      rw [← MulAut.conj_apply, conj_toPerm_affineMap]
      refine (mem_regularSubgroupOfGamma_iff hγ).mpr ⟨α x, ?_⟩
      rw [hconj x α, MulAut.conj_apply]
  have h23 : (N.subgroupOf (rightHolomorph G)).Normal ↔
      (MulAut.toPerm G).range ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)) := by
    rw [Subgroup.normal_subgroupOf_iff (regularSubgroupOfGamma_le_rightHolomorph γ hγ)]
    refine ⟨fun hnorm ↦ (range_toPerm_le_rightHolomorph G).trans
        (Subgroup.le_normalizer_iff.mpr fun k hk n hn ↦ hnorm n k hn hk),
      fun haut n k hn hk ↦ ?_⟩
    have hnorm : rightHolomorph G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)) := by
      rw [rightHolomorph_eq_sup]
      have h4 := h34.mp haut
      have h24_iff : (IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y) ↔
          IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x) :=
        (isGammaFunEq_and_hom_tfae γ).out 1 2
      have hbi : (rightRegSubgroup G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G))) ↔
          (IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y) :=
        (isBiSkewBrace_gammaSkewRightBrace_tfae γ).out 2 3
      exact sup_le (hbi.mpr (h24_iff.mpr ⟨h4.1, fun x y ↦ h4.2 x (γ y)⟩)) haut
    exact Subgroup.le_normalizer_iff.mp hnorm k hk n hn
  have h45 : (IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) ↔
      ((∀ x y : G, γ (x * y) = γ x * γ y) ∧
        ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) := by
    refine ⟨fun ⟨_, hconj⟩ ↦ ⟨?_, hconj⟩, fun ⟨hhom, hconj⟩ ↦
        ⟨(isGammaFunEq_iff γ).mpr fun x y ↦ ?_, hconj⟩⟩
    · have hiff : (IsGammaFunEq γ ∧ ∀ x y : G, γ (x * y) = γ x * γ y) ↔
          IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x) :=
        (isGammaFunEq_and_hom_tfae γ).out 1 2
      exact (hiff.mpr ⟨hγ, fun x y ↦ hconj x (γ y)⟩).2
    · rw [hhom ((γ y) x) y, hconj x (γ y)]; simp [MulAut.conj_apply]
  tfae_have 1 ↔ 4 := h14
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 ↔ 3 := h23
  tfae_have 4 ↔ 5 := h45
  tfae_finish

/-- Normality of `regularSubgroupOfGamma γ hγ` inside `rightHolomorph G` implies that
`GammaSkewRightBrace γ` is a bi-skew brace. -/
theorem isBiSkewBrace_of_normal_regularSubgroupOfGamma (γ : G → MulAut G)
    [Fact (IsGammaFunEq γ)]
    (h : (regularSubgroupOfGamma γ Fact.out |>.subgroupOf (rightHolomorph G)).Normal) :
    SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ) := by
  have hiff24 : (regularSubgroupOfGamma γ Fact.out |>.subgroupOf (rightHolomorph G)).Normal ↔
      IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x) :=
    (normal_regularSubgroupOfGamma_tfae γ).out 2 4
  have h4 := hiff24.mp h
  have hiff14 : SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ) ↔
      IsGammaFunEq γ ∧ ∀ x y : G, γ ((γ y) x) = MulAut.conj (γ y) (γ x) :=
    (isBiSkewBrace_gammaSkewRightBrace_tfae γ).out 1 4
  exact hiff14.mpr ⟨h4.1, fun x y ↦ h4.2 x (γ y)⟩

/-- Without assuming `IsGammaFunEq γ` a priori, the gamma functional equation plus conjugation
equivariance is equivalent to the multiplicative homomorphism property plus conjugation
equivariance. -/
theorem isGammaFunEq_and_conj_iff_hom_and_conj (γ : G → MulAut G) :
    (IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) ↔
      ((∀ x y : G, γ (x * y) = γ x * γ y) ∧
        ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) := by
  refine ⟨fun ⟨hγ, hconj⟩ ↦ ?_, fun ⟨hhom, hconj⟩ ↦
      ⟨(isGammaFunEq_iff γ).mpr fun x y ↦ ?_, hconj⟩⟩
  · let instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
    have hiff : (IsGammaFunEq γ ∧ ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) ↔
        ((∀ x y : G, γ (x * y) = γ x * γ y) ∧
          ∀ (x : G) (α : MulAut G), γ (α x) = MulAut.conj α (γ x)) :=
      (normal_regularSubgroupOfGamma_tfae γ).out 4 5
    exact hiff.mp ⟨hγ, hconj⟩
  · rw [hhom ((γ y) x) y, hconj x (γ y)]; simp [MulAut.conj_apply]

end BiSkewAndNormal

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

private def zmodScaleAut (n : ℕ) (k inv : ZMod n) (hk1 : inv * k = 1) (hk2 : k * inv = 1) :
    MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd (k * x.toAdd)
  invFun x := Multiplicative.ofAdd (inv * x.toAdd)
  left_inv x := by apply Multiplicative.toAdd.injective; simp [← mul_assoc, hk1]
  right_inv x := by apply Multiplicative.toAdd.injective; simp [← mul_assoc, hk2]
  map_mul' x y := by apply Multiplicative.toAdd.injective; simp [mul_add]

private def zmodAffineGamma (n : ℕ) (c : ZMod n) (inv : ZMod n → ZMod n)
    (h1 : ∀ t, inv t * (c * t + 1) = 1) (h2 : ∀ t, (c * t + 1) * inv t = 1) :
    Multiplicative (ZMod n) → MulAut (Multiplicative (ZMod n)) :=
  fun x ↦ zmodScaleAut n (c * x.toAdd + 1) (inv x.toAdd) (h1 x.toAdd) (h2 x.toAdd)

private theorem zmodAffineGamma_isGammaFunEq (n : ℕ) (c : ZMod n) (inv : ZMod n → ZMod n)
    (h1 : ∀ t, inv t * (c * t + 1) = 1) (h2 : ∀ t, (c * t + 1) * inv t = 1) :
    IsGammaFunEq (zmodAffineGamma n c inv h1 h2) := by
  rw [isGammaFunEq_iff]
  intro a b; ext z
  simp only [zmodAffineGamma, zmodScaleAut, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    toAdd_ofAdd, toAdd_mul]
  ring

private theorem zmodAffineGamma_hom (n : ℕ) (c : ZMod n) (inv : ZMod n → ZMod n)
    (h1 : ∀ t, inv t * (c * t + 1) = 1) (h2 : ∀ t, (c * t + 1) * inv t = 1)
    (hsq : c * c = 0) (x y : Multiplicative (ZMod n)) :
    zmodAffineGamma n c inv h1 h2 (x * y) =
      zmodAffineGamma n c inv h1 h2 x * zmodAffineGamma n c inv h1 h2 y := by
  ext z
  simp only [zmodAffineGamma, zmodScaleAut, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    toAdd_ofAdd, toAdd_mul]
  calc (c * (x.toAdd + y.toAdd) + 1) * z.toAdd
      = (c * x.toAdd + 1) * ((c * y.toAdd + 1) * z.toAdd) -
          (c * c) * x.toAdd * y.toAdd * z.toAdd := by ring
    _ = (c * x.toAdd + 1) * ((c * y.toAdd + 1) * z.toAdd) := by rw [hsq]; ring

private theorem zmodFour_sq_eq_one (t : ZMod 4) : (2 * t + 1) * (2 * t + 1) = 1 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc (2 * t + 1) * (2 * t + 1) = (4 : ZMod 4) * t * t + (4 : ZMod 4) * t + 1 := by ring
    _ = 1 := by rw [h4]; ring

private def zmodFourGamma : Multiplicative (ZMod 4) → MulAut (Multiplicative (ZMod 4)) :=
  zmodAffineGamma 4 2 (fun t ↦ 2 * t + 1) zmodFour_sq_eq_one zmodFour_sq_eq_one

/-- Non-trivial normal bi-skew gamma function witness on `Multiplicative (ZMod 4)`. -/
theorem exists_nontrivial_normal_biSkew_zmod_four :
    ∃ (γ : Multiplicative (ZMod 4) → MulAut (Multiplicative (ZMod 4)))
      (hγ : IsGammaFunEq γ),
      (∃ x : Multiplicative (ZMod 4), γ x ≠ 1) ∧
      ((regularSubgroupOfGamma γ hγ).subgroupOf
        (rightHolomorph (Multiplicative (ZMod 4)))).Normal ∧
      let _instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
      SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hγ : IsGammaFunEq zmodFourGamma := zmodAffineGamma_isGammaFunEq 4 2 _ _ _
  let instFact : Fact (IsGammaFunEq zmodFourGamma) := ⟨hγ⟩
  have hhom : ∀ x y : Multiplicative (ZMod 4),
      zmodFourGamma (x * y) = zmodFourGamma x * zmodFourGamma y :=
    zmodAffineGamma_hom 4 2 _ _ _ h4
  have hconj : ∀ (x : Multiplicative (ZMod 4)) (α : MulAut (Multiplicative (ZMod 4))),
      zmodFourGamma (α x) = MulAut.conj α (zmodFourGamma x) := by
    intro x α
    have hα : ∃ m : ZMod 4,
        ∀ u : Multiplicative (ZMod 4), α u = Multiplicative.ofAdd (m * u.toAdd) :=
      ⟨(α (Multiplicative.ofAdd 1)).toAdd, fun u ↦ by
        have hu : u = (Multiplicative.ofAdd 1) ^ u.toAdd.val :=
          Multiplicative.toAdd.injective (by simp [toAdd_pow])
        rw [hu, map_pow]; exact Multiplicative.toAdd.injective (by simp [toAdd_pow]; ring)⟩
    rcases hα with ⟨m, hm⟩
    have hm_odd : m = 1 ∨ m = 3 := by
      obtain ⟨y, hy⟩ := α.surjective (Multiplicative.ofAdd 1)
      have h1 : (1 : ZMod 4) = m * y.toAdd := congrArg Multiplicative.toAdd (hy.symm.trans (hm y))
      fin_cases m
      · exfalso; fin_cases y <;> revert h1 <;> decide
      · left; rfl
      · exfalso; fin_cases y <;> revert h1 <;> decide
      · right; rfl
    have hcomm : MulAut.conj α (zmodFourGamma x) = zmodFourGamma x := by
      ext z; rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply]
      simp only [zmodFourGamma, zmodAffineGamma, zmodScaleAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        hm, toAdd_ofAdd]
      have hzm : m * (α.symm z).toAdd = z.toAdd := by
        have hz := congrArg Multiplicative.toAdd (α.apply_symm_apply z)
        rwa [hm (α.symm z), toAdd_ofAdd] at hz
      calc m * ((2 * x.toAdd + 1) * (α.symm z).toAdd)
          = (2 * x.toAdd + 1) * (m * (α.symm z).toAdd) := by ring
        _ = (2 * x.toAdd + 1) * z.toAdd := by rw [hzm]
    rw [hcomm]; ext z
    simp only [zmodFourGamma, zmodAffineGamma, zmodScaleAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      toAdd_ofAdd, hm x]
    rcases hm_odd with rfl | rfl
    · ring
    · calc (2 * (3 * x.toAdd) + 1) * z.toAdd
          = (2 * x.toAdd + 1) * z.toAdd + (4 : ZMod 4) * x.toAdd * z.toAdd := by ring
        _ = (2 * x.toAdd + 1) * z.toAdd := by rw [h4]; ring
  have hiff25 : ((regularSubgroupOfGamma zmodFourGamma hγ).subgroupOf
        (rightHolomorph (Multiplicative (ZMod 4)))).Normal ↔
      (∀ x y : Multiplicative (ZMod 4),
          zmodFourGamma (x * y) = zmodFourGamma x * zmodFourGamma y) ∧
        ∀ (x : Multiplicative (ZMod 4)) (α : MulAut (Multiplicative (ZMod 4))),
          zmodFourGamma (α x) = MulAut.conj α (zmodFourGamma x) :=
    (normal_regularSubgroupOfGamma_tfae zmodFourGamma).out 2 5
  have hnorm : ((regularSubgroupOfGamma zmodFourGamma hγ).subgroupOf
      (rightHolomorph (Multiplicative (ZMod 4)))).Normal := hiff25.mpr ⟨hhom, hconj⟩
  refine ⟨zmodFourGamma, hγ, ⟨Multiplicative.ofAdd 1, fun h1 ↦ ?_⟩, hnorm,
    isBiSkewBrace_of_normal_regularSubgroupOfGamma zmodFourGamma hnorm⟩
  have hev := MulEquiv.ext_iff.mp h1 (Multiplicative.ofAdd 1); revert hev; decide

private theorem zmodEight_sq_eq_one (t : ZMod 8) : (2 * t + 1) * (2 * t + 1) = 1 := by
  fin_cases t <;> decide

private def zmodEightAffineGamma :
    Multiplicative (ZMod 8) → MulAut (Multiplicative (ZMod 8)) :=
  zmodAffineGamma 8 2 (fun t ↦ 2 * t + 1) zmodEight_sq_eq_one zmodEight_sq_eq_one

/-- Non-bi-skew gamma function witness on `Multiplicative (ZMod 8)`: satisfies `IsGammaFunEq`
yet fails the multiplicative homomorphism property and bi-skewness. -/
theorem exists_gammaFun_not_isBiSkewBrace_zmod_eight :
    ∃ (γ : Multiplicative (ZMod 8) → MulAut (Multiplicative (ZMod 8)))
      (hγ : IsGammaFunEq γ),
      let _instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
      ¬ SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ) := by
  have hγ : IsGammaFunEq zmodEightAffineGamma := zmodAffineGamma_isGammaFunEq 8 2 _ _ _
  let instFact : Fact (IsGammaFunEq zmodEightAffineGamma) := ⟨hγ⟩
  refine ⟨zmodEightAffineGamma, hγ, fun hbi ↦ ?_⟩
  have hiff13 : SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace zmodEightAffineGamma) ↔
      IsGammaFunEq zmodEightAffineGamma ∧
        ∀ x y : Multiplicative (ZMod 8),
          zmodEightAffineGamma (x * y) = zmodEightAffineGamma x * zmodEightAffineGamma y :=
    (isBiSkewBrace_gammaSkewRightBrace_tfae zmodEightAffineGamma).out 1 3
  have h11 := MulEquiv.ext_iff.mp
    ((hiff13.mp hbi).2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
  revert h11; decide

private theorem zmodNine_mul_inv (t : ZMod 9) : (1 - 3 * t) * (3 * t + 1) = 1 := by
  have h9 : (9 : ZMod 9) = 0 := by decide
  calc (1 - 3 * t) * (3 * t + 1) = 1 - (9 : ZMod 9) * t * t := by ring
    _ = 1 := by rw [h9]; ring

private def zmodNineAffineGamma :
    Multiplicative (ZMod 9) → MulAut (Multiplicative (ZMod 9)) :=
  zmodAffineGamma 9 3 (fun t ↦ 1 - 3 * t) zmodNine_mul_inv
    (fun t ↦ by rw [mul_comm]; exact zmodNine_mul_inv t)

/-- Bi-skew, non-normal regular subgroup witness on `Multiplicative (ZMod 9)`: satisfies
`SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ)` while its regular subgroup is not normal in
`rightHolomorph`. -/
theorem exists_isBiSkewBrace_not_normal_zmod_nine :
    ∃ (γ : Multiplicative (ZMod 9) → MulAut (Multiplicative (ZMod 9)))
      (hγ : IsGammaFunEq γ),
      (let _instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
       SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace γ)) ∧
      ¬ ((regularSubgroupOfGamma γ hγ).subgroupOf
        (rightHolomorph (Multiplicative (ZMod 9)))).Normal := by
  have h9 : (9 : ZMod 9) = 0 := by decide
  have hγ : IsGammaFunEq zmodNineAffineGamma := zmodAffineGamma_isGammaFunEq 9 3 _ _ _
  let instFact : Fact (IsGammaFunEq zmodNineAffineGamma) := ⟨hγ⟩
  have hiff13 : SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace zmodNineAffineGamma) ↔
      IsGammaFunEq zmodNineAffineGamma ∧
        ∀ x y : Multiplicative (ZMod 9),
          zmodNineAffineGamma (x * y) = zmodNineAffineGamma x * zmodNineAffineGamma y :=
    (isBiSkewBrace_gammaSkewRightBrace_tfae zmodNineAffineGamma).out 1 3
  have hbi : SkewRightBrace.IsBiSkewBrace (GammaSkewRightBrace zmodNineAffineGamma) :=
    hiff13.mpr ⟨hγ, zmodAffineGamma_hom 9 3 _ _ _ h9⟩
  refine ⟨zmodNineAffineGamma, hγ, hbi, fun hnorm ↦ ?_⟩
  have hiff24 : ((regularSubgroupOfGamma zmodNineAffineGamma hγ).subgroupOf
        (rightHolomorph (Multiplicative (ZMod 9)))).Normal ↔
      IsGammaFunEq zmodNineAffineGamma ∧
        ∀ (x : Multiplicative (ZMod 9)) (α : MulAut (Multiplicative (ZMod 9))),
          zmodNineAffineGamma (α x) = MulAut.conj α (zmodNineAffineGamma x) :=
    (normal_regularSubgroupOfGamma_tfae zmodNineAffineGamma).out 2 4
  have heq := MulEquiv.ext_iff.mp
    ((hiff24.mp hnorm).2 (Multiplicative.ofAdd 1) (zmodScaleAut 9 2 5 (by decide) (by decide)))
    (Multiplicative.ofAdd 1)
  revert heq; decide

end Witnesses

end Holomorph
