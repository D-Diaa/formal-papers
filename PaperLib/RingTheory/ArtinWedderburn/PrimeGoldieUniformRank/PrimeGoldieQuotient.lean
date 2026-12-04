module

public import PaperLib.RingTheory.OreLocalization.DenominatorSet

import PaperLib.RingTheory.OreLocalization.UniformDimAdditivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.FinCases

/-!
# Goldie Uniform Dimension, Right Singular Ideal, and Prime Right Goldie Quotient Rings

This module develops the right-sided Goldie theory and uniqueness of uniform rank over
associative unital rings:

1. **Uniform right ideals, right uniform dimension, and Steinitz/Kurosh--Ore replacement**:
   - `IsUniformRightIdeal`, `rightUniformDim`, opposite-ring duality with `Ring.leftUniformDim`,
     existence of finite independent essential families of uniform submodules
     (`exists_iSupIndep_isUniform_isEssential`), Steinitz/Kurosh--Ore replacement
     (`steinitz_replacement_isUniform_isEssential`), and well-definedness of Goldie uniform
     dimension via essential direct sums of uniform submodules
     (`goldieUniformDim_directSumEssential_wellDefined`,
     `rightUniformDim_directSumEssential_wellDefined`).
2. **The right singular ideal and Goldie's Regular Element Theorem**:
   - `rightSingularIdeal` as a `TwoSidedIdeal R`, equality with `Module.singularSubmodule Rᵐᵒᵖ R`,
     characterization of `Ring.IsRightNonsingular R`, vanishing of `rightSingularIdeal R` and the
     essential-regular correspondence `TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰` over semiprime
     right Goldie rings (`rightSingularIdeal_zero_essentialRegular_goldie`), and the prime right
     Goldie corollary for nonzero two-sided ideals.
3. **Semiprime and prime right Goldie quotient rings**:
   - Canonical classical right quotient ring `rightGoldieQuotient R := (GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ`,
     embedding `rightNumeratorHom`, right Ore localization theorem, characterization of semiprime
     right Goldie rings as right orders in semisimple Artinian rings
     (`semiprimeRightGoldie_oreSet_artinianQuotient`,
     `isSemiprimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization`), Goldie's Second
     Theorem on the right with Wedderburn--Artin matrix form
     (`primeRightGoldie_simpleArtinian_matrixQuotient`,
     `isPrimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization`), and separating
     witnesses on `Matrix (Fin 2) (Fin 2) ℤ`, `ZMod 4`, and `ℕ → ZMod 2`.
-/

public section

open scoped BigOperators nonZeroDivisors

namespace RingTheory.GKRegevGoldie

section UniformDimensionAndReplacement

/-! ### 1. Uniform Right Ideals, Right Uniform Dimension, and Steinitz Replacement -/

/-- A right ideal `I : Submodule Rᵐᵒᵖ R` is a **uniform right ideal** if it is a uniform
right `R`-module (`Module.IsUniform Rᵐᵒᵖ I`). -/
def IsUniformRightIdeal (R : Type*) [Ring R] (I : Submodule Rᵐᵒᵖ R) : Prop :=
  Module.IsUniform Rᵐᵒᵖ I

/-- Definitional unfolding of `IsUniformRightIdeal`. -/
theorem isUniformRightIdeal_def (R : Type*) [Ring R] (I : Submodule Rᵐᵒᵖ R) :
    IsUniformRightIdeal R I = Module.IsUniform Rᵐᵒᵖ I := by
  unfold IsUniformRightIdeal
  rfl

/-- Characterization of `IsUniformRightIdeal` via `Module.IsUniform Rᵐᵒᵖ I`. -/
@[simp, grind =]
theorem isUniformRightIdeal_iff {R : Type*} [Ring R] {I : Submodule Rᵐᵒᵖ R} :
    IsUniformRightIdeal R I ↔ Module.IsUniform Rᵐᵒᵖ I := by
  unfold IsUniformRightIdeal
  rfl

/-- Characterization of `IsUniformRightIdeal` in terms of nonzero sub-right ideals having nonzero
intersection. -/
theorem isUniformRightIdeal_iff_inf_ne_bot {R : Type*} [Ring R] {I : Submodule Rᵐᵒᵖ R} :
    IsUniformRightIdeal R I ↔
      I ≠ ⊥ ∧ ∀ ⦃J K : Submodule Rᵐᵒᵖ R⦄, J ≤ I → K ≤ I → J ≠ ⊥ → K ≠ ⊥ → J ⊓ K ≠ ⊥ := by
  rw [isUniformRightIdeal_iff, Module.isUniform_iff_inf_ne_bot]
  constructor
  · rintro ⟨hnt, hinf⟩
    refine ⟨Submodule.ne_bot_iff _ |>.mpr ?_, fun J K hJI hKI hJ hK hbot ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := hnt
      by_cases hx0 : x = 0
      · exact ⟨y.1, y.2, fun hy0 ↦ hxy (hx0.trans (Subtype.ext hy0).symm)⟩
      · exact ⟨x.1, x.2, fun hx0' ↦ hx0 (Subtype.ext hx0')⟩
    · let J' : Submodule Rᵐᵒᵖ I := J.comap I.subtype
      let K' : Submodule Rᵐᵒᵖ I := K.comap I.subtype
      have hJ' : J' ≠ ⊥ := fun h0 ↦ hJ <| by
        have hmap := Submodule.map_comap_subtype I J
        change J'.map I.subtype = I ⊓ J at hmap
        rw [h0, Submodule.map_bot, inf_of_le_right hJI] at hmap
        exact hmap.symm
      have hK' : K' ≠ ⊥ := fun h0 ↦ hK <| by
        have hmap := Submodule.map_comap_subtype I K
        change K'.map I.subtype = I ⊓ K at hmap
        rw [h0, Submodule.map_bot, inf_of_le_right hKI] at hmap
        exact hmap.symm
      obtain ⟨⟨x, hxI⟩, ⟨hxJ, hxK⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hinf hJ' hK')
      have hxbot : x ∈ (⊥ : Submodule Rᵐᵒᵖ R) := hbot ▸ ⟨hxJ, hxK⟩
      exact hx0 (Subtype.ext ((Submodule.mem_bot Rᵐᵒᵖ).mp hxbot))
  · rintro ⟨hI, hinf⟩
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff _).mp hI
    refine ⟨⟨⟨x, hxI⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩, fun J K hJ hK hbot ↦ ?_⟩
    have hJmap : J.map I.subtype ≠ ⊥ := by
      intro h0
      apply hJ
      rw [eq_bot_iff]
      intro y hy
      have hy0 : (y : R) ∈ (⊥ : Submodule Rᵐᵒᵖ R) := h0 ▸ Submodule.mem_map_of_mem hy
      exact (Submodule.mem_bot Rᵐᵒᵖ).mpr (Subtype.ext ((Submodule.mem_bot Rᵐᵒᵖ).mp hy0))
    have hKmap : K.map I.subtype ≠ ⊥ := by
      intro h0
      apply hK
      rw [eq_bot_iff]
      intro y hy
      have hy0 : (y : R) ∈ (⊥ : Submodule Rᵐᵒᵖ R) := h0 ▸ Submodule.mem_map_of_mem hy
      exact (Submodule.mem_bot Rᵐᵒᵖ).mpr (Subtype.ext ((Submodule.mem_bot Rᵐᵒᵖ).mp hy0))
    obtain ⟨z, ⟨hzJ, hzK⟩, hz0⟩ :=
      (Submodule.ne_bot_iff _).mp (hinf (Submodule.map_subtype_le I J)
        (Submodule.map_subtype_le I K) hJmap hKmap)
    rcases hzJ with ⟨a, haJ, rfl⟩
    rcases hzK with ⟨b, hbK, hab⟩
    have haeqb : a = b := Subtype.ext hab.symm
    have hab_bot : a ∈ (⊥ : Submodule Rᵐᵒᵖ I) := hbot ▸ ⟨haJ, haeqb ▸ hbK⟩
    exact hz0 (congrArg Subtype.val ((Submodule.mem_bot Rᵐᵒᵖ).mp hab_bot))

/-- A right ideal is uniform if and only if its uniform dimension over `Rᵐᵒᵖ` equals `1`. -/
theorem isUniformRightIdeal_iff_uniformDim_eq_one {R : Type*} [Ring R]
    {I : Submodule Rᵐᵒᵖ R} :
    IsUniformRightIdeal R I ↔ Module.uniformDim Rᵐᵒᵖ I = 1 :=
  (Module.uniformDim_eq_one_iff Rᵐᵒᵖ I).symm

/-- The **right Goldie uniform dimension** of a ring `R`, defined as `Module.uniformDim Rᵐᵒᵖ R`. -/
noncomputable def rightUniformDim (R : Type*) [Ring R] : ℕ∞ :=
  Module.uniformDim Rᵐᵒᵖ R

/-- Definitional unfolding of `rightUniformDim`. -/
theorem rightUniformDim_def (R : Type*) [Ring R] :
    rightUniformDim R = Module.uniformDim Rᵐᵒᵖ R := by
  unfold rightUniformDim
  rfl

/-- The right uniform dimension of `R` equals the left uniform dimension of `Rᵐᵒᵖ`. -/
theorem rightUniformDim_eq_leftUniformDim_op (R : Type*) [Ring R] :
    rightUniformDim R = Ring.leftUniformDim Rᵐᵒᵖ := by
  rw [rightUniformDim_def, Ring.leftUniformDim_def]
  exact (MulOpposite.opLinearEquiv Rᵐᵒᵖ).uniformDim_eq

/-- Equivalence between `rightUniformDim R = k` and `Ring.leftUniformDim Rᵐᵒᵖ = k`. -/
theorem rightUniformDim_iff_leftUniformDim_op (R : Type*) [Ring R] (k : ℕ∞) :
    rightUniformDim R = k ↔ Ring.leftUniformDim Rᵐᵒᵖ = k := by
  rw [rightUniformDim_eq_leftUniformDim_op]

/-- The right uniform dimension of `R` vanishes if and only if `R` is a subsingleton. -/
theorem rightUniformDim_eq_zero_iff (R : Type*) [Ring R] :
    rightUniformDim R = 0 ↔ Subsingleton R := by
  rw [rightUniformDim_def, Module.uniformDim_eq_zero_iff]

/-- The right uniform dimension of `R` equals `1` if and only if `R_R` is a uniform module. -/
theorem rightUniformDim_eq_one_iff_isUniform (R : Type*) [Ring R] :
    rightUniformDim R = 1 ↔ Module.IsUniform Rᵐᵒᵖ R :=
  Module.uniformDim_eq_one_iff Rᵐᵒᵖ R

/-- The right uniform dimension of `R` equals `1` if and only if `⊤` is a uniform right ideal. -/
theorem rightUniformDim_eq_one_iff_isUniformRightIdeal_top (R : Type*) [Ring R] :
    rightUniformDim R = 1 ↔ IsUniformRightIdeal R ⊤ := by
  rw [rightUniformDim_def, isUniformRightIdeal_iff, ← Module.uniformDim_eq_one_iff,
    (Submodule.topEquiv : (⊤ : Submodule Rᵐᵒᵖ R) ≃ₗ[Rᵐᵒᵖ] R).uniformDim_eq]

private lemma disjoint_sup_right_of_disjoint_sup_left {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] {a b c : α} (hab : Disjoint a b) (habc : Disjoint (a ⊔ b) c) :
    Disjoint a (c ⊔ b) := by
  rw [disjoint_iff] at hab habc ⊢
  have hmod : (c ⊔ b) ⊓ (a ⊔ b) = b := by
    rw [sup_comm c b, sup_inf_assoc_of_le c (le_sup_right : b ≤ a ⊔ b),
      inf_comm c (a ⊔ b), habc, sup_bot_eq]
  calc
    a ⊓ (c ⊔ b) = (a ⊓ (a ⊔ b)) ⊓ (c ⊔ b) := by
      rw [inf_of_le_left (le_sup_left : a ≤ a ⊔ b)]
    _ = a ⊓ ((c ⊔ b) ⊓ (a ⊔ b)) := by rw [inf_assoc, inf_comm (a ⊔ b) (c ⊔ b)]
    _ = a ⊓ b := by rw [hmod]
    _ = ⊥ := hab

private lemma map_ne_bot_of_injective {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    {K : Submodule R M} (hK : K ≠ ⊥) : K.map f ≠ ⊥ := by
  intro hc
  apply hK
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ (⊥ : Submodule R N) := hc ▸ Submodule.mem_map_of_mem hx
  exact (Submodule.mem_bot R).mpr (hf (by rw [(Submodule.mem_bot R).mp hfx, map_zero]))

private lemma hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (hfin : Module.uniformDim R M ≠ ⊤) :
    Module.HasIndependentSubmodulesOfCard R M (Module.uniformDim R M).toNat := by
  rcases ENat.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
  rw [← hm, ENat.toNat_natCast]
  rcases m with _ | m
  · exact Module.HasIndependentSubmodulesOfCard.zero R M
  · by_contra hnot
    have hle : Module.uniformDim R M ≤ (m : ℕ∞) := by
      rw [Module.uniformDim_le_iff]
      intro n hn
      by_contra! hgt
      have hsucc : m + 1 ≤ n := by exact_mod_cast Order.add_one_le_of_lt hgt
      exact hnot (hn.anti hsucc)
    rw [← hm] at hle
    norm_cast at hle
    omega

private lemma not_hasIndependentSubmodulesOfCard_toNat_succ_of_ne_top
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (hfin : Module.uniformDim R M ≠ ⊤) :
    ¬ Module.HasIndependentSubmodulesOfCard R M ((Module.uniformDim R M).toNat + 1) := by
  intro hsucc
  have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hsucc
  rw [Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hfin] at hle
  rcases ENat.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
  rw [← hm] at hle
  norm_cast at hle
  omega

private lemma isUniform_of_not_hasIndependentSubmodulesOfCard_succ
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M} (hne : ∀ i, U i ≠ ⊥) (hind : iSupIndep U)
    (hmax : ¬ Module.HasIndependentSubmodulesOfCard R M (m + 1)) (i₀ : Fin m) :
    Module.IsUniform R (U i₀) := by
  rw [Module.isUniform_iff_not_disjoint]
  refine ⟨?_, fun I J hI hJ hdisj ↦ ?_⟩
  · obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U i₀)).mp (hne i₀)
    exact ⟨⟨⟨x, hxU⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩
  · apply hmax
    let I' : Submodule R M := I.map (U i₀).subtype
    let J' : Submodule R M := J.map (U i₀).subtype
    have hI'ne : I' ≠ ⊥ := map_ne_bot_of_injective (U i₀).subtype (U i₀).injective_subtype hI
    have hJ'ne : J' ≠ ⊥ := map_ne_bot_of_injective (U i₀).subtype (U i₀).injective_subtype hJ
    have hI'le : I' ≤ U i₀ := Submodule.map_subtype_le (U i₀) I
    have hJ'le : J' ≤ U i₀ := Submodule.map_subtype_le (U i₀) J
    have hI'J'_disj : Disjoint I' J' := by
      rw [disjoint_iff]
      have hmap := Submodule.map_inf (U i₀).subtype (U i₀).injective_subtype (p := I) (q := J)
      rw [disjoint_iff.mp hdisj, Submodule.map_bot] at hmap
      exact hmap.symm
    let U' : Fin (m + 1) → Submodule R M :=
      Fin.cases (motive := fun _ ↦ Submodule R M) I' (Function.update U i₀ J')
    refine ⟨U', ?_, ?_⟩
    · intro k
      refine Fin.cases (motive := fun k ↦ U' k ≠ ⊥) hI'ne (fun i ↦ ?_) k
      by_cases hi : i = i₀
      · rw [hi]
        simp only [U', Fin.cases_succ, Function.update_self]
        exact hJ'ne
      · simp only [U', Fin.cases_succ, Function.update_of_ne hi]
        exact hne i
    · intro k
      refine Fin.cases
        (motive := fun k ↦ Disjoint (U' k) (⨆ (l : Fin (m + 1)) (_ : l ≠ k), U' l))
        ?_ (fun i ↦ ?_) k
      · change Disjoint I' (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l)
        have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l) ≤
            J' ⊔ (⨆ (i : Fin m) (_ : i ≠ i₀), U i) := by
          refine iSup₂_le fun l hl ↦ ?_
          refine Fin.cases
            (motive := fun l ↦ l ≠ 0 → U' l ≤ J' ⊔ (⨆ (i : Fin m) (_ : i ≠ i₀), U i))
            (fun h0 ↦ (h0 rfl).elim) (fun i _ ↦ ?_) l hl
          by_cases hi : i = i₀
          · rw [hi]
            simp only [U', Fin.cases_succ, Function.update_self]
            exact le_sup_left
          · simp only [U', Fin.cases_succ, Function.update_of_ne hi]
            exact le_sup_of_le_right (le_iSup₂ (f := fun r (_ : r ≠ i₀) ↦ U r) i hi)
        refine Disjoint.mono_right hsup ?_
        rw [sup_comm]
        exact disjoint_sup_right_of_disjoint_sup_left hI'J'_disj
          ((hind i₀).mono_left (sup_le hI'le hJ'le))
      · change Disjoint (Function.update U i₀ J' i)
          (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l)
        by_cases hi : i = i₀
        · rw [hi]
          simp only [Function.update_self]
          have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i₀.succ), U' l) ≤
              I' ⊔ (⨆ (r : Fin m) (_ : r ≠ i₀), U r) := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.cases
              (motive := fun l ↦ l ≠ i₀.succ → U' l ≤ I' ⊔ (⨆ (r : Fin m) (_ : r ≠ i₀), U r))
              (fun _ ↦ le_sup_left) (fun r hr ↦ ?_) l hl
            have hne_r : r ≠ i₀ := fun h ↦ hr (congrArg Fin.succ h)
            simp only [U', Fin.cases_succ, Function.update_of_ne hne_r]
            exact le_sup_of_le_right (le_iSup₂ (f := fun s (_ : s ≠ i₀) ↦ U s) r hne_r)
          refine Disjoint.mono_right hsup ?_
          rw [sup_comm]
          exact disjoint_sup_right_of_disjoint_sup_left hI'J'_disj.symm
            ((hind i₀).mono_left (sup_le hJ'le hI'le))
        · simp only [Function.update_of_ne hi]
          have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l) ≤
              ⨆ (r : Fin m) (_ : r ≠ i), U r := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.cases
              (motive := fun l ↦ l ≠ i.succ → U' l ≤ ⨆ (r : Fin m) (_ : r ≠ i), U r)
              (fun _ ↦ ?_) (fun r hr ↦ ?_) l hl
            · exact hI'le.trans (le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) i₀ (Ne.symm hi))
            · have hne_r : r ≠ i := fun h ↦ hr (congrArg Fin.succ h)
              by_cases hr₀ : r = i₀
              · rw [hr₀]
                simp only [U', Fin.cases_succ, Function.update_self]
                exact hJ'le.trans (le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) i₀ (hr₀ ▸ hne_r))
              · simp only [U', Fin.cases_succ, Function.update_of_ne hr₀]
                exact le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) r hne_r
          exact (hind i).mono_right hsup

private lemma isEssential_iSup_of_not_hasIndependentSubmodulesOfCard_succ
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M} (hne : ∀ i, U i ≠ ⊥) (hind : iSupIndep U)
    (hmax : ¬ Module.HasIndependentSubmodulesOfCard R M (m + 1)) :
    TauCeti.IsEssential (⨆ i, U i) := by
  rw [TauCeti.isEssential_iff]
  intro K hinf
  by_contra hK
  apply hmax
  let U' : Fin (m + 1) → Submodule R M := Fin.cases (motive := fun _ ↦ Submodule R M) K U
  refine ⟨U', ?_, ?_⟩
  · intro j
    refine Fin.cases (motive := fun j ↦ U' j ≠ ⊥) hK (fun i ↦ hne i) j
  · intro j
    refine Fin.cases
      (motive := fun j ↦ Disjoint (U' j) (⨆ (l : Fin (m + 1)) (_ : l ≠ j), U' l))
      ?_ (fun i ↦ ?_) j
    · change Disjoint K (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l) ≤ ⨆ i, U i := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases
          (motive := fun l ↦ l ≠ 0 → U' l ≤ ⨆ i, U i)
          (fun h0 ↦ (h0 rfl).elim) (fun i _ ↦ le_iSup U i) l hl
      exact (disjoint_iff.mpr hinf).symm.mono_right hsup
    · change Disjoint (U i) (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l) ≤
          K ⊔ (⨆ (i' : Fin m) (_ : i' ≠ i), U i') := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases
          (motive := fun l ↦ l ≠ i.succ → U' l ≤ K ⊔ (⨆ (i' : Fin m) (_ : i' ≠ i), U i'))
          (fun _ ↦ le_sup_left) (fun i' hi' ↦ ?_) l hl
        have hne_i : i' ≠ i := fun h ↦ hi' (congrArg Fin.succ h)
        exact le_sup_of_le_right
          (le_iSup₂ (f := fun r (_ : r ≠ i) ↦ U r) i' hne_i)
      refine Disjoint.mono_right hsup ?_
      refine disjoint_sup_right_of_disjoint_sup_left (hind i) ?_
      refine (disjoint_iff.mpr hinf).mono_left (sup_le (le_iSup U i) ?_)
      exact iSup₂_le fun i' _ ↦ le_iSup U i'

/-- Any module `M` with finite Goldie dimension (`Module.HasFiniteGoldieDim R M`) contains a finite
supremum-independent family of uniform submodules whose supremum is essential in `M`. -/
theorem exists_iSupIndep_isUniform_isEssential
    (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [hM : Module.HasFiniteGoldieDim R M] :
    ∃ (n : ℕ) (U : Fin n → Submodule R M),
      iSupIndep U ∧ (∀ i, Module.IsUniform R (U i)) ∧ TauCeti.IsEssential (⨆ i, U i) := by
  have hfin : Module.uniformDim R M ≠ ⊤ :=
    (Module.hasFiniteGoldieDim_iff_uniformDim_lt_top R M).mp hM |>.ne
  let n : ℕ := (Module.uniformDim R M).toNat
  obtain ⟨U, hUne, hUind⟩ := hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top hfin
  have hmax : ¬ Module.HasIndependentSubmodulesOfCard R M (n + 1) :=
    not_hasIndependentSubmodulesOfCard_toNat_succ_of_ne_top hfin
  exact ⟨n, U, hUind,
    fun i ↦ isUniform_of_not_hasIndependentSubmodulesOfCard_succ hUne hUind hmax i,
    isEssential_iSup_of_not_hasIndependentSubmodulesOfCard_succ hUne hUind hmax⟩

/-- Right-ideal specialization: if `R_R` has finite Goldie dimension, then `R` contains a finite
supremum-independent family of uniform right ideals whose supremum is an essential right ideal. -/
theorem exists_iSupIndep_isUniformRightIdeal_isEssential
    (R : Type*) [Ring R] [Module.HasFiniteGoldieDim Rᵐᵒᵖ R] :
    ∃ (n : ℕ) (U : Fin n → Submodule Rᵐᵒᵖ R),
      iSupIndep U ∧ (∀ i, IsUniformRightIdeal R (U i)) ∧ TauCeti.IsEssential (⨆ i, U i) :=
  exists_iSupIndep_isUniform_isEssential Rᵐᵒᵖ R

private lemma isEssential_uniformDim_eq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {E : Submodule R M} (hE : TauCeti.IsEssential E) :
    Module.uniformDim R E = Module.uniformDim R M :=
  le_antisymm E.uniformDim_le
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        (hE.hasIndependentSubmodulesOfCard hn))

private lemma iSupIndep_of_map_injective {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    {ι : Sort*} {u : ι → Submodule R M} (hu : iSupIndep fun i ↦ (u i).map f) :
    iSupIndep u := by
  intro i
  rw [disjoint_iff]
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_inf _ hf, Submodule.map_iSup]
  have hsup : (⨆ j, (⨆ (_ : j ≠ i), u j).map f) = ⨆ (j) (_ : j ≠ i), (u j).map f := by
    refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
    · by_cases hji : j = i
      · subst hji; simp
      · rw [iSup_pos hji]
        exact le_iSup₂ (f := fun k (_ : k ≠ i) ↦ (u k).map f) j hji
    · have h1 : u j ≤ ⨆ (_ : j ≠ i), u j := le_iSup (fun _ : j ≠ i ↦ u j) hj
      exact (Submodule.map_mono h1).trans
        (le_iSup (fun k ↦ (⨆ (_ : k ≠ i), u k).map f) j)
  rw [hsup, Submodule.map_bot]
  exact disjoint_iff.mp (hu i)

private lemma uniformDim_eq_card_of_iSupIndep_isUniform_isEssential
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M}
    (hUind : iSupIndep U) (hUunif : ∀ i, Module.IsUniform R (U i))
    (hUess : TauCeti.IsEssential (⨆ i, U i)) :
    Module.uniformDim R M = (m : ℕ∞) := by
  let E : Submodule R M := ⨆ i, U i
  let U' : Fin m → Submodule R E := fun i ↦ (U i).comap E.subtype
  have hmapU' : ∀ i, (U' i).map E.subtype = U i := fun i ↦ by
    rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup U i)]
  have hU'ind : iSupIndep U' := by
    refine iSupIndep_of_map_injective E.subtype E.injective_subtype ?_
    simpa [hmapU'] using hUind
  have hU'top : iSup U' = ⊤ := by
    apply Submodule.map_injective_of_injective E.injective_subtype
    change (⨆ i, U' i).map E.subtype = (⊤ : Submodule R E).map E.subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    simp only [hmapU']
    rfl
  have hint : DirectSum.IsInternal U' :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hU'ind hU'top
  let eE : (Π₀ i : Fin m, U' i) ≃ₗ[R] E :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap U') hint
  have hdim_U' : ∀ i, Module.uniformDim R (U' i) = 1 := fun i ↦ by
    have hrange : LinearMap.range (E.subtype.comp (U' i).subtype) = U i := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hmapU']
    let eUi : U' i ≃ₗ[R] U i :=
      (LinearEquiv.ofInjective (E.subtype.comp (U' i).subtype)
        (E.injective_subtype.comp (U' i).injective_subtype)).trans
        (LinearEquiv.ofEq _ _ hrange)
    rw [eUi.uniformDim_eq, (Module.uniformDim_eq_one_iff R (U i)).mpr (hUunif i)]
  calc
    Module.uniformDim R M = Module.uniformDim R E := (isEssential_uniformDim_eq hUess).symm
    _ = Module.uniformDim R (Π₀ i : Fin m, U' i) := eE.symm.uniformDim_eq
    _ = ∑ i : Fin m, Module.uniformDim R (U' i) := Module.uniformDim_finsupp R (fun i ↦ U' i)
    _ = ∑ _ : Fin m, (1 : ℕ∞) := Finset.sum_congr rfl fun i _ ↦ hdim_U' i
    _ = (m : ℕ∞) := by simp

/-- **Well-definedness of Goldie uniform dimension via essential direct sums**: any two finite
independent families of uniform submodules `U : Fin m → Submodule R M` and
`V : Fin n → Submodule R M` with essential supremum have the same cardinality `m = n`, and this
common cardinality equals `Module.uniformDim R M`. -/
theorem goldieUniformDim_directSumEssential_wellDefined
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m n : ℕ} {U : Fin m → Submodule R M} {V : Fin n → Submodule R M}
    (hUind : iSupIndep U) (hVind : iSupIndep V)
    (hUunif : ∀ i, Module.IsUniform R (U i)) (hVunif : ∀ j, Module.IsUniform R (V j))
    (hUess : TauCeti.IsEssential (⨆ i, U i)) (hVess : TauCeti.IsEssential (⨆ j, V j)) :
    m = n ∧ Module.uniformDim R M = (m : ℕ∞) := by
  have hm := uniformDim_eq_card_of_iSupIndep_isUniform_isEssential hUind hUunif hUess
  have hn := uniformDim_eq_card_of_iSupIndep_isUniform_isEssential hVind hVunif hVess
  have hmn : (m : ℕ∞) = (n : ℕ∞) := hm.symm.trans hn
  exact ⟨Nat.cast_inj.mp hmn, hm⟩

/-- Right-ideal specialization of `goldieUniformDim_directSumEssential_wellDefined`: any two finite
independent essential decompositions into uniform right ideals have the same length, equal to
`rightUniformDim R`. -/
theorem rightUniformDim_directSumEssential_wellDefined
    {R : Type*} [Ring R]
    {m n : ℕ} {U : Fin m → Submodule Rᵐᵒᵖ R} {V : Fin n → Submodule Rᵐᵒᵖ R}
    (hUind : iSupIndep U) (hVind : iSupIndep V)
    (hUunif : ∀ i, IsUniformRightIdeal R (U i))
    (hVunif : ∀ j, IsUniformRightIdeal R (V j))
    (hUess : TauCeti.IsEssential (⨆ i, U i)) (hVess : TauCeti.IsEssential (⨆ j, V j)) :
    m = n ∧ rightUniformDim R = (m : ℕ∞) :=
  goldieUniformDim_directSumEssential_wellDefined hUind hVind hUunif hVunif hUess hVess

private lemma isEssential_iInf_fin {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    ∀ {n : ℕ} (P : Fin n → Submodule R M),
      (∀ i, TauCeti.IsEssential (P i)) → TauCeti.IsEssential (⨅ i, P i)
  | 0, P, _ => by
    rw [iInf_of_empty]
    exact TauCeti.isEssential_top
  | n + 1, P, hP => by
    have heq : (⨅ i : Fin (n + 1), P i) = P 0 ⊓ ⨅ i : Fin n, P i.succ := by
      refine le_antisymm (le_inf (iInf_le P 0) (le_iInf fun i ↦ iInf_le P i.succ)) ?_
      refine le_iInf fun i ↦ Fin.cases (motive := fun i ↦ P 0 ⊓ (⨅ j : Fin n, P j.succ) ≤ P i)
        inf_le_left (fun j ↦ inf_le_right.trans (iInf_le (fun r ↦ P r.succ) j)) i
    rw [heq]
    exact (hP 0).inf (isEssential_iInf_fin (fun i ↦ P i.succ) fun i ↦ hP i.succ)

private lemma exists_sum_of_mem_iSup_fin {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    ∀ {n : ℕ} (U : Fin n → Submodule R M) {x : M}, x ∈ ⨆ i, U i →
      ∃ u : Fin n → M, (∀ i, u i ∈ U i) ∧ x = ∑ i, u i
  | 0, U, x, hx => by
    have hbot : (⨆ i : Fin 0, U i) = ⊥ := by simp
    rw [hbot, Submodule.mem_bot] at hx
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hx]⟩
  | n + 1, U, x, hx => by
    have hsup : (⨆ i : Fin (n + 1), U i) = U 0 ⊔ ⨆ i : Fin n, U i.succ := by
      refine le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_left
        (fun j ↦ le_sup_of_le_right (le_iSup (fun r : Fin n ↦ U r.succ) j)) i) ?_
      exact sup_le (le_iSup U 0) (iSup_le fun j ↦ le_iSup U j.succ)
    rw [hsup, Submodule.mem_sup] at hx
    rcases hx with ⟨u₀, hu₀, y, hy, rfl⟩
    obtain ⟨u', hu', hy_sum⟩ := exists_sum_of_mem_iSup_fin (fun i ↦ U i.succ) hy
    refine ⟨Fin.cons u₀ u', fun i ↦ Fin.cases hu₀ hu' i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hy_sum]

private lemma iSup_iInf_disjoint_of_iSupIndep {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M} (hUind : iSupIndep U) :
    (⨆ i, U i) ⊓ (⨅ i : Fin m, ⨆ (j : Fin m) (_ : j ≠ i), U j) = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hx_sup, hx_inf⟩
  obtain ⟨u, hu, rfl⟩ := exists_sum_of_mem_iSup_fin U hx_sup
  have hu0 : ∀ i : Fin m, u i = 0 := fun i ↦ by
    have hxi : (∑ j : Fin m, u j) ∈ ⨆ (j : Fin m) (_ : j ≠ i), U j :=
      (Submodule.mem_iInf _).mp hx_inf i
    have hrest : (∑ j ∈ Finset.univ.erase i, u j) ∈ ⨆ (j : Fin m) (_ : j ≠ i), U j :=
      Submodule.sum_mem _ fun j hj ↦
        Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hu j)
    have hui_eq : u i = (∑ j : Fin m, u j) - ∑ j ∈ Finset.univ.erase i, u j := by
      have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
      exact eq_sub_of_add_eq hsplit
    have hui_mem : u i ∈ ⨆ (j : Fin m) (_ : j ≠ i), U j := by
      rw [hui_eq]
      exact Submodule.sub_mem _ hxi hrest
    exact (Submodule.mem_bot R).mp ((disjoint_iff.mp (hUind i)) ▸ ⟨hu i, hui_mem⟩)
  rw [Submodule.mem_bot]
  exact Finset.sum_eq_zero fun i _ ↦ hu0 i

private lemma exists_disjoint_iSup_ne_of_isUniform
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M}
    (hUind : iSupIndep U) (hUess : TauCeti.IsEssential (⨆ i, U i))
    {W : Submodule R M} (hWunif : Module.IsUniform R W) :
    ∃ i₀ : Fin m, Disjoint W (⨆ (j : Fin m) (_ : j ≠ i₀), U j) := by
  let B : Fin m → Submodule R M := fun i ↦ ⨆ (j : Fin m) (_ : j ≠ i), U j
  by_contra hno
  push Not at hno
  have hBcomap_ne : ∀ i : Fin m, (B i).comap W.subtype ≠ ⊥ := fun i hbot ↦ by
    apply hno i
    rw [disjoint_iff]
    have hmap := Submodule.map_comap_subtype W (B i)
    rw [hbot, Submodule.map_bot] at hmap
    exact hmap.symm
  have hBcomap_ess : ∀ i : Fin m, TauCeti.IsEssential ((B i).comap W.subtype) :=
    fun i ↦ hWunif.isEssential_of_ne_bot (hBcomap_ne i)
  have hInf_ess : TauCeti.IsEssential (⨅ i : Fin m, (B i).comap W.subtype) :=
    isEssential_iInf_fin _ hBcomap_ess
  have hcomap_eq : (⨅ i : Fin m, (B i).comap W.subtype) = (⨅ i : Fin m, B i).comap W.subtype := by
    ext x
    simp
  rw [hcomap_eq] at hInf_ess
  have _ : Nontrivial W := hWunif.nontrivial
  have hInf_ne : (⨅ i : Fin m, B i).comap W.subtype ≠ ⊥ := hInf_ess.ne_bot
  have hB_inf_ne : (⨅ i : Fin m, B i) ≠ ⊥ := fun h0 ↦ hInf_ne (by simp [h0])
  have hsup_inf_bot : (⨆ i, U i) ⊓ (⨅ i : Fin m, B i) = ⊥ :=
    iSup_iInf_disjoint_of_iSupIndep hUind
  exact hB_inf_ne (TauCeti.isEssential_iff.mp hUess _ hsup_inf_bot)

private lemma iSupIndep_update_of_disjoint
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M} (hUind : iSupIndep U)
    {W : Submodule R M} {i₀ : Fin m}
    (hdisj : Disjoint W (⨆ (j : Fin m) (_ : j ≠ i₀), U j)) :
    iSupIndep (Function.update U i₀ W) := by
  intro k
  by_cases hk : k = i₀
  · subst hk
    simp only [Function.update_self]
    refine hdisj.mono_right (iSup₂_le fun j hj ↦ ?_)
    rw [Function.update_of_ne hj]
    exact le_iSup₂ (f := fun r (_ : r ≠ k) ↦ U r) j hj
  · simp only [Function.update_of_ne hk]
    have hsup_le : (⨆ (j : Fin m) (_ : j ≠ k), Function.update U i₀ W j) ≤
        W ⊔ ⨆ (j : Fin m) (_ : j ≠ i₀ ∧ j ≠ k), U j := by
      refine iSup₂_le fun j hj ↦ ?_
      by_cases hji : j = i₀
      · subst hji
        simp only [Function.update_self]
        exact le_sup_left
      · simp only [Function.update_of_ne hji]
        exact le_sup_of_le_right (le_iSup₂ (f := fun r (_ : r ≠ i₀ ∧ r ≠ k) ↦ U r) j ⟨hji, hj⟩)
    refine Disjoint.mono_right hsup_le ?_
    refine disjoint_sup_right_of_disjoint_sup_left ?_ ?_
    · refine (hUind k).mono_right (iSup₂_le fun j hj ↦ ?_)
      exact le_iSup₂ (f := fun r (_ : r ≠ k) ↦ U r) j hj.2
    · refine hdisj.symm.mono_left (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun r (_ : r ≠ i₀) ↦ U r) k hk
      · exact iSup₂_le fun j hj ↦ le_iSup₂ (f := fun r (_ : r ≠ i₀) ↦ U r) j hj.1

/-- **Steinitz / Kurosh--Ore replacement (independence preservation)**: given a supremum-independent
family `U : Fin m → Submodule R M` with essential supremum and a uniform submodule
`W : Submodule R M`, there exists an index `i₀ : Fin m` such that replacing `U i₀` with `W`
preserves `iSupIndep`. -/
theorem steinitz_replacement_isUniform_iSupIndep
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M}
    (hUind : iSupIndep U) (hUess : TauCeti.IsEssential (⨆ i, U i))
    {W : Submodule R M} (hWunif : Module.IsUniform R W) :
    ∃ i₀ : Fin m, iSupIndep (Function.update U i₀ W) := by
  obtain ⟨i₀, hdisj⟩ := exists_disjoint_iSup_ne_of_isUniform hUind hUess hWunif
  exact ⟨i₀, iSupIndep_update_of_disjoint hUind hdisj⟩

/-- **Steinitz / Kurosh--Ore replacement theorem**: given a supremum-independent family
`U : Fin m → Submodule R M` of uniform submodules whose supremum is essential in `M`, and any
uniform submodule `W : Submodule R M`, there exists an index `i₀ : Fin m` such that replacing
`U i₀` with `W` preserves both `iSupIndep` and essentiality of the supremum. -/
theorem steinitz_replacement_isUniform_isEssential
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {m : ℕ} {U : Fin m → Submodule R M}
    (hUind : iSupIndep U) (hUunif : ∀ i, Module.IsUniform R (U i))
    (hUess : TauCeti.IsEssential (⨆ i, U i))
    {W : Submodule R M} (hWunif : Module.IsUniform R W) :
    ∃ i₀ : Fin m,
      iSupIndep (Function.update U i₀ W) ∧ TauCeti.IsEssential (⨆ i, Function.update U i₀ W i) := by
  obtain ⟨i₀, hdisj⟩ := exists_disjoint_iSup_ne_of_isUniform hUind hUess hWunif
  let U' : Fin m → Submodule R M := Function.update U i₀ W
  have hU'ind : iSupIndep U' := iSupIndep_update_of_disjoint hUind hdisj
  have hdimM : Module.uniformDim R M = (m : ℕ∞) :=
    uniformDim_eq_card_of_iSupIndep_isUniform_isEssential hUind hUunif hUess
  have hU'ne : ∀ i, U' i ≠ ⊥ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      simp only [U', Function.update_self]
      have _ : Nontrivial W := hWunif.nontrivial
      obtain ⟨x, hx0⟩ := exists_ne (0 : W)
      exact (Submodule.ne_bot_iff _).mpr ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h)⟩
    · simp only [U', Function.update_of_ne hi]
      have _ : Nontrivial (U i) := (hUunif i).nontrivial
      obtain ⟨x, hx0⟩ := exists_ne (0 : U i)
      exact (Submodule.ne_bot_iff _).mpr ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h)⟩
  refine ⟨i₀, hU'ind, TauCeti.isEssential_iff.mpr fun K hinf ↦ ?_⟩
  by_contra hKne
  have hcard : Module.HasIndependentSubmodulesOfCard R M (m + 1) := by
    let V : Fin (m + 1) → Submodule R M := Fin.cases (motive := fun _ ↦ Submodule R M) K U'
    refine ⟨V, fun j ↦ Fin.cases hKne hU'ne j, fun j ↦ ?_⟩
    refine Fin.cases (motive := fun j ↦ Disjoint (V j) (⨆ (l : Fin (m + 1)) (_ : l ≠ j), V l))
      ?_ (fun i ↦ ?_) j
    · change Disjoint K (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), V l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), V l) ≤ ⨆ i, U' i := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases (motive := fun l ↦ l ≠ 0 → V l ≤ ⨆ i, U' i)
          (fun h0 ↦ (h0 rfl).elim) (fun i _ ↦ le_iSup U' i) l hl
      exact (disjoint_iff.mpr hinf).symm.mono_right hsup
    · change Disjoint (U' i) (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), V l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), V l) ≤
          K ⊔ ⨆ (i' : Fin m) (_ : i' ≠ i), U' i' := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases (motive := fun l ↦ l ≠ i.succ →
            V l ≤ K ⊔ ⨆ (i' : Fin m) (_ : i' ≠ i), U' i')
          (fun _ ↦ le_sup_left) (fun i' hi' ↦ ?_) l hl
        exact le_sup_of_le_right
          (le_iSup₂ (f := fun r (_ : r ≠ i) ↦ U' r) i' (fun h ↦ hi' (congrArg Fin.succ h)))
      refine Disjoint.mono_right hsup ?_
      refine disjoint_sup_right_of_disjoint_sup_left (hU'ind i) ?_
      exact (disjoint_iff.mpr hinf).mono_left
        (sup_le (le_iSup U' i) (iSup₂_le fun i' _ ↦ le_iSup U' i'))
  have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hcard
  rw [hdimM] at hle
  norm_cast at hle
  omega

end UniformDimensionAndReplacement

section RightSingularIdealAndGoldieRegular

/-! ### 2. Right Singular Ideal and Goldie's Regular Element Theorem -/

/-- The **right singular ideal** $Z(R_R)$ of a ring `R`, as a `TwoSidedIdeal R`: the set of
elements `x : R` whose right annihilator `{y : R | x * y =
  0}` is an essential right ideal of `R`. -/
def rightSingularIdeal (R : Type*) [Ring R] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk'
    {x : R | TauCeti.IsEssential (Ring.rightAnnihilator ({x} : Set R))}
    (Module.mem_singularSubmodule_mulOpposite_self_iff.mp
      (Module.singularSubmodule Rᵐᵒᵖ R).zero_mem)
    (fun hx hy ↦ Module.mem_singularSubmodule_mulOpposite_self_iff.mp
      ((Module.singularSubmodule Rᵐᵒᵖ R).add_mem
        (Module.mem_singularSubmodule_mulOpposite_self_iff.mpr hx)
        (Module.mem_singularSubmodule_mulOpposite_self_iff.mpr hy)))
    (fun hx ↦ Module.mem_singularSubmodule_mulOpposite_self_iff.mp
      ((Module.singularSubmodule Rᵐᵒᵖ R).neg_mem
        (Module.mem_singularSubmodule_mulOpposite_self_iff.mpr hx)))
    (fun {r x} hx ↦ hx.mono fun y hy ↦ by
      rw [Ring.mem_rightAnnihilator] at hy ⊢
      intro z hz
      rw [Set.mem_singleton_iff.mp hz, mul_assoc, hy x rfl, mul_zero])
    (fun {x r} hx ↦ by
      refine Module.mem_singularSubmodule_mulOpposite_self_iff.mp ?_
      change MulOpposite.op r • x ∈ Module.singularSubmodule Rᵐᵒᵖ R
      exact (Module.singularSubmodule Rᵐᵒᵖ R).smul_mem (MulOpposite.op r)
        (Module.mem_singularSubmodule_mulOpposite_self_iff.mpr hx))

/-- Definitional carrier characterization of `rightSingularIdeal`. -/
theorem rightSingularIdeal_def (R : Type*) [Ring R] :
    (rightSingularIdeal R : Set R) =
      {x : R | TauCeti.IsEssential (Ring.rightAnnihilator ({x} : Set R))} :=
  TwoSidedIdeal.coe_mk' ..

/-- Membership characterization for `rightSingularIdeal`. -/
@[simp, grind =]
theorem mem_rightSingularIdeal_iff {R : Type*} [Ring R] {x : R} :
    x ∈ rightSingularIdeal R ↔ TauCeti.IsEssential (Ring.rightAnnihilator ({x} : Set R)) :=
  TwoSidedIdeal.mem_mk' ..

/-- The underlying set of `rightSingularIdeal R` coincides with that of
`Module.singularSubmodule Rᵐᵒᵖ R`. -/
theorem coe_rightSingularIdeal_eq_singularSubmodule (R : Type*) [Ring R] :
    (rightSingularIdeal R : Set R) = (Module.singularSubmodule Rᵐᵒᵖ R : Set R) := by
  ext x
  change x ∈ rightSingularIdeal R ↔ x ∈ Module.singularSubmodule Rᵐᵒᵖ R
  rw [mem_rightSingularIdeal_iff, Module.mem_singularSubmodule_mulOpposite_self_iff]

private lemma twoSidedIdeal_eq_bot_iff {R : Type*} [Ring R] {I : TwoSidedIdeal R} :
    I = ⊥ ↔ ∀ x ∈ I, x = 0 := by
  rw [TwoSidedIdeal.ext_iff]
  refine ⟨fun h x hx ↦ (TwoSidedIdeal.mem_bot R).mp ((h x).mp hx), fun h x ↦ ⟨fun hx ↦
      (TwoSidedIdeal.mem_bot R).mpr (h x hx), fun hx ↦ by
    rw [(TwoSidedIdeal.mem_bot R).mp hx]
    exact I.zero_mem⟩⟩

/-- The right singular ideal vanishes (`rightSingularIdeal R = ⊥`) if and only if `R` is right
nonsingular (`Ring.IsRightNonsingular R`). -/
theorem rightSingularIdeal_eq_bot_iff_isRightNonsingular (R : Type*) [Ring R] :
    rightSingularIdeal R = ⊥ ↔ Ring.IsRightNonsingular R := by
  rw [Ring.isRightNonsingular_iff, Module.isNonsingular_iff, twoSidedIdeal_eq_bot_iff,
    Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
  · rwa [mem_rightSingularIdeal_iff, ← Module.mem_singularSubmodule_mulOpposite_self_iff]
  · rwa [Module.mem_singularSubmodule_mulOpposite_self_iff, ← mem_rightSingularIdeal_iff]

/-- **Goldie's Regular Element Theorem (right form)**: over any semiprime right Goldie ring `R`,
the right singular ideal `rightSingularIdeal R` vanishes, and a right ideal
`I : Submodule Rᵐᵒᵖ R` is essential if and only if it contains a two-sided regular element
`c ∈ R⁰`. -/
theorem rightSingularIdeal_zero_essentialRegular_goldie
    {R : Type*} [Ring R] [IsSemiprimeRing R] (hG : IsRightGoldieRing R) :
    rightSingularIdeal R = ⊥ ∧
      ∀ I : Submodule Rᵐᵒᵖ R, TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰ := by
  have hbot : rightSingularIdeal R = ⊥ :=
    (rightSingularIdeal_eq_bot_iff_isRightNonsingular R).mpr
      (‹IsSemiprimeRing R›.isRightNonsingular_of_hasRightAnnihilatorACC hG.hasRightAnnihilatorACC)
  refine ⟨hbot, fun I ↦ ?_⟩
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr inferInstance
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  let I' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := I.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap
  rw [← TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ)]
  change TauCeti.IsEssential I' ↔ _
  rw [hsp_op.isEssential_iff_exists_mem_nonZeroDivisors hG_op]
  constructor
  · rintro ⟨c', hc'I', hc'0⟩
    rcases hc'I' with ⟨c, hcI, rfl⟩
    exact ⟨c, hcI, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp hc'0⟩
  · rintro ⟨c, hcI, hc0⟩
    exact ⟨MulOpposite.op c, ⟨c, hcI, rfl⟩,
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr hc0⟩

/-- View a two-sided ideal `I : TwoSidedIdeal R` as a right ideal `Submodule Rᵐᵒᵖ R`. -/
def rightSubmoduleOfTwoSided {R : Type*} [Ring R] (I : TwoSidedIdeal R) : Submodule Rᵐᵒᵖ R where
  carrier := (I : Set R)
  add_mem' hx hy := I.add_mem hx hy
  zero_mem' := I.zero_mem
  smul_mem' r _ hx := I.mul_mem_right _ r.unop hx

/-- Definitional carrier characterization of `rightSubmoduleOfTwoSided`. -/
theorem rightSubmoduleOfTwoSided_def {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    (rightSubmoduleOfTwoSided I : Set R) = (I : Set R) := by
  unfold rightSubmoduleOfTwoSided
  rfl

/-- Membership characterization for `rightSubmoduleOfTwoSided`. -/
@[simp, grind =]
theorem mem_rightSubmoduleOfTwoSided_iff {R : Type*} [Ring R] {I : TwoSidedIdeal R} {x : R} :
    x ∈ rightSubmoduleOfTwoSided I ↔ x ∈ I := by
  unfold rightSubmoduleOfTwoSided
  rfl

/-- **Prime right Goldie corollary**: over any prime right Goldie ring `R`, every nonzero two-sided
ideal `I : TwoSidedIdeal R` is essential as a right ideal and contains a regular element `c ∈ R⁰`.
-/
theorem isPrimeRing_isEssential_and_exists_nonZeroDivisor_of_ne_bot
    {R : Type*} [Ring R] [hp : IsPrimeRing R] (hG : IsRightGoldieRing R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    TauCeti.IsEssential (rightSubmoduleOfTwoSided I) ∧ ∃ c ∈ I, c ∈ R⁰ := by
  have hxne : ∃ x ∈ I, x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hI (twoSidedIdeal_eq_bot_iff.mpr hnone)
  rcases hxne with ⟨x, hxI, hx0⟩
  have hess : TauCeti.IsEssential (rightSubmoduleOfTwoSided I) := by
    rw [TauCeti.isEssential_iff]
    intro J hinf
    rw [eq_bot_iff]
    intro y hyJ
    have hyrx : ∀ r : R, y * r * x = 0 := fun r ↦ by
      have hmI : y * r * x ∈ rightSubmoduleOfTwoSided I := by
        rw [mem_rightSubmoduleOfTwoSided_iff]
        exact I.mul_mem_left (y * r) x hxI
      have hmJ : y * r * x ∈ J := by
        have h1 : y * r ∈ J := J.smul_mem (MulOpposite.op r) hyJ
        exact J.smul_mem (MulOpposite.op x) h1
      exact (Submodule.mem_bot Rᵐᵒᵖ).mp (hinf ▸ ⟨hmI, hmJ⟩)
    rw [Submodule.mem_bot]
    exact (hp.eq_zero_or_eq_zero hyrx).resolve_right hx0
  have hsp : IsSemiprimeRing R := IsPrimeRing.toIsSemiprimeRing
  have hreg := ((rightSingularIdeal_zero_essentialRegular_goldie hG).2
    (rightSubmoduleOfTwoSided I)).mp hess
  exact ⟨hess, by simpa [mem_rightSubmoduleOfTwoSided_iff] using hreg⟩

end RightSingularIdealAndGoldieRegular

section RightGoldieQuotientAndSemiprimePrime

universe u

/-! ### 3. Canonical Right Goldie Quotient Ring and Semiprime / Prime Theorems -/

/-- The canonical classical right quotient ring `(GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ` of `R` at `R⁰`. -/
abbrev rightGoldieQuotient (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] : Type _ :=
  (GoldieQuotient Rᵐᵒᵖ)ᵐᵒᵖ

/-- The canonical ring homomorphism `R →+* rightGoldieQuotient R` given by
`r ↦ op (numeratorRingHom (op r))`. -/
noncomputable def rightNumeratorHom (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] :
    R →+* rightGoldieQuotient R where
  toFun r := MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op r))
  map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
  map_mul' a b := by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]

/-- Definitional pointwise characterization of `rightNumeratorHom`. -/
theorem rightNumeratorHom_def (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] :
    (rightNumeratorHom R : R → rightGoldieQuotient R) =
      fun r ↦ MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op r)) := by
  unfold rightNumeratorHom
  rfl

/-- Evaluation of `rightNumeratorHom` at `r : R`. -/
@[grind =]
theorem rightNumeratorHom_apply (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] (r : R) :
    rightNumeratorHom R r =
      MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op r)) := by
  unfold rightNumeratorHom
  rfl

/-- `rightNumeratorHom R : R →+* rightGoldieQuotient R` is a right Ore localization of `R` at
`R⁰`. -/
theorem isRightOreLocalization_rightNumeratorHom
    (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] :
    OreLocalization.IsRightOreLocalization R⁰ (rightNumeratorHom R) := by
  have hleft := GoldieQuotient.isLeftOreLocalization_numeratorRingHom (R := Rᵐᵒᵖ)
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_, fun q ↦ ?_⟩
  · exact MulOpposite.op_injective (hleft.injective (MulOpposite.op_injective hab))
  · let s' : (Rᵐᵒᵖ)⁰ := ⟨MulOpposite.op (s : R),
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr s.2⟩
    exact (hleft.isUnit s').op
  · obtain ⟨a', s', hs'q⟩ := hleft.exists_mul_eq q.unop
    refine ⟨a'.unop, ⟨s'.1.unop, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp s'.2⟩, ?_⟩
    apply MulOpposite.unop_injective
    simpa [rightNumeratorHom_apply] using hs'q

/-- `rightNumeratorHom R : R →+* rightGoldieQuotient R` is injective. -/
theorem rightNumeratorHom_injective (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰] :
    Function.Injective (rightNumeratorHom R) :=
  (isRightOreLocalization_rightNumeratorHom R).injective

/-- Every element of `rightGoldieQuotient R` can be written as a right fraction `r * s⁻¹`. -/
theorem rightGoldieQuotient_eq_mul_inv (R : Type*) [Ring R] [OreLocalization.OreSet (Rᵐᵒᵖ)⁰]
    (q : rightGoldieQuotient R) :
    ∃ (r : R) (s : R⁰) (u : (rightGoldieQuotient R)ˣ),
      (u : rightGoldieQuotient R) = rightNumeratorHom R (s : R) ∧
      q = rightNumeratorHom R r * ↑u⁻¹ := by
  obtain ⟨r, s, hqs⟩ := (isRightOreLocalization_rightNumeratorHom R).exists_mul_eq q
  obtain ⟨u, hu⟩ := (isRightOreLocalization_rightNumeratorHom R).isUnit s
  refine ⟨r, s, u, hu, ?_⟩
  calc
    q = q * (↑u * ↑u⁻¹) := by simp
    _ = (q * rightNumeratorHom R (s : R)) * ↑u⁻¹ := by rw [← mul_assoc, hu]
    _ = rightNumeratorHom R r * ↑u⁻¹ := by rw [hqs]

private theorem isRightOreLocalization_op_iff {R Q : Type*} [Ring R] [Ring Q] (h : R →+* Q) :
    OreLocalization.IsRightOreLocalization R⁰ h ↔
      OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op := by
  refine ⟨fun hh ↦ ⟨fun a b hab ↦ ?_, fun s ↦ ?_, fun q ↦ ?_⟩,
      fun hh ↦ ⟨fun a b hab ↦ ?_, fun s ↦ ?_, fun q ↦ ?_⟩⟩
  · exact MulOpposite.unop_injective (hh.injective (MulOpposite.op_injective hab))
  · let s' : R⁰ := ⟨s.1.unop, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp s.2⟩
    simpa [RingHom.op] using (hh.isUnit s').op
  · obtain ⟨a, s, hqa⟩ := hh.exists_mul_eq q.unop
    refine ⟨MulOpposite.op a, ⟨MulOpposite.op (s : R),
        OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr s.2⟩, ?_⟩
    apply MulOpposite.unop_injective
    simpa [RingHom.op] using hqa
  · exact MulOpposite.op_injective (hh.injective (MulOpposite.unop_injective (by
      simpa [RingHom.op] using congrArg MulOpposite.op hab)))
  · let s' : (Rᵐᵒᵖ)⁰ := ⟨MulOpposite.op (s : R),
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr s.2⟩
    obtain ⟨u, hu⟩ := hh.isUnit s'
    refine ⟨⟨u.val.unop, u.inv.unop,
      MulOpposite.op_injective (by simp),
      MulOpposite.op_injective (by simp)⟩, MulOpposite.op_injective ?_⟩
    simpa [RingHom.op, s'] using hu
  · obtain ⟨a', s', hqa⟩ := hh.exists_mul_eq (MulOpposite.op q)
    refine ⟨a'.unop, ⟨s'.1.unop, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp s'.2⟩, ?_⟩
    apply MulOpposite.op_injective
    simpa [RingHom.op] using hqa

/-- A unital ring `Q` is simple (`IsSimpleRing`) if and only if `Qᵐᵒᵖ` is simple. -/
theorem isSimpleRing_mulOpposite_iff {Q : Type*} [Ring Q] :
    IsSimpleRing Qᵐᵒᵖ ↔ IsSimpleRing Q := by
  rw [isSimpleRing_iff_isTwoSided_imp, isSimpleRing_iff_isTwoSided_imp,
    MulOpposite.opEquiv.symm.nontrivial_congr]
  refine and_congr_right' ⟨fun h I hI ↦ ?_, fun h J hJ ↦ ?_⟩
  · let J : Ideal Qᵐᵒᵖ :=
      { carrier := {x : Qᵐᵒᵖ | x.unop ∈ I}
        zero_mem' := I.zero_mem
        add_mem' := fun hx hy ↦ I.add_mem hx hy
        smul_mem' := fun c _ hx ↦ hI.mul_mem_of_left c.unop hx }
    have hJtwo : J.IsTwoSided := ⟨fun {a} b ha ↦ I.mul_mem_left b.unop ha⟩
    rcases h J hJtwo with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxJ : MulOpposite.op x ∈ J := hx
      rw [hbot, Submodule.mem_bot] at hxJ
      exact (Submodule.mem_bot Q).mpr ((MulOpposite.op_eq_zero_iff x).mp hxJ)
    · right
      rw [eq_top_iff]
      intro x _
      have hxJ : MulOpposite.op x ∈ J := htop ▸ Submodule.mem_top
      exact hxJ
  · let I : Ideal Q :=
      { carrier := {x : Q | MulOpposite.op x ∈ J}
        zero_mem' := J.zero_mem
        add_mem' := fun hx hy ↦ J.add_mem hx hy
        smul_mem' := fun c _ hx ↦ hJ.mul_mem_of_left (MulOpposite.op c) hx }
    have hItwo : I.IsTwoSided := ⟨fun {a} b ha ↦ J.mul_mem_left (MulOpposite.op b) ha⟩
    rcases h I hItwo with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxI : x.unop ∈ I := by simpa [I] using hx
      rw [hbot, Submodule.mem_bot] at hxI
      exact (Submodule.mem_bot Qᵐᵒᵖ).mpr ((MulOpposite.unop_eq_zero_iff x).mp hxI)
    · right
      rw [eq_top_iff]
      intro x _
      have hxI : x.unop ∈ I := htop ▸ Submodule.mem_top
      simpa [I] using hxI

/-- **Goldie's First Theorem (right form, general ring)**: for any semiprime right Goldie ring `R`,
`R⁰` satisfies the right Ore condition and admits a canonical right Goldie quotient ring `Q`
which is semisimple, left Artinian, and right Artinian (`IsArtinianRing Qᵐᵒᵖ`). -/
theorem semiprimeRightGoldie_artinianQuotient
    {R : Type u} [Ring R] [hsp : IsSemiprimeRing R] (hG : IsRightGoldieRing R) :
    OreLocalization.SatisfiesRightOre R⁰ ∧
      Nonempty (OreLocalization.OreSet (Rᵐᵒᵖ)⁰) ∧
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧
        IsSemisimpleRing Q ∧ IsArtinianRing Q ∧ IsArtinianRing Qᵐᵒᵖ := by
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr hsp
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  let hOre : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hsp_op.oreSetLeftGoldie hG_op
  let _ : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hOre
  have hss_op : IsSemisimpleRing (GoldieQuotient Rᵐᵒᵖ) :=
    hsp_op.isSemisimpleRing_goldieQuotient hG_op
  have hss : IsSemisimpleRing (rightGoldieQuotient R) :=
    isSemisimpleRing_mulOpposite_iff.mpr hss_op
  have hart : IsArtinianRing (rightGoldieQuotient R) := inferInstance
  have hart_op : IsArtinianRing (rightGoldieQuotient R)ᵐᵒᵖ :=
    have : IsSemisimpleRing (rightGoldieQuotient R)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
    inferInstance
  exact ⟨hsp.satisfiesRightOre_nonZeroDivisors hG, ⟨hOre⟩,
    rightGoldieQuotient R, inferInstance, rightNumeratorHom R,
    isRightOreLocalization_rightNumeratorHom R, hss, hart, hart_op⟩

/-- **Goldie's First Theorem (right form with denominator set)**: for any nontrivial semiprime
right Goldie ring `R`, `R⁰` is a right Ore and right denominator set (`IsRightDenominatorSet R⁰`),
and `R` admits a semisimple, left and right Artinian classical right quotient ring. -/
theorem semiprimeRightGoldie_oreSet_artinianQuotient
    {R : Type u} [Ring R] [Nontrivial R] [IsSemiprimeRing R] (hG : IsRightGoldieRing R) :
    OreLocalization.SatisfiesRightOre R⁰ ∧
      OreLocalization.IsRightDenominatorSet R⁰ ∧
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧
        IsSemisimpleRing Q ∧ IsArtinianRing Q ∧ IsArtinianRing Qᵐᵒᵖ := by
  obtain ⟨hsat, ⟨hOre⟩, Q, _, h, hh, hss, hart, hart_op⟩ :=
    semiprimeRightGoldie_artinianQuotient (R := R) hG
  have h0 : (0 : Rᵐᵒᵖ) ∉ (Rᵐᵒᵖ)⁰ := by
    intro hmem
    exact one_ne_zero (MulOpposite.unop_injective
      ((mem_nonZeroDivisors_iff.mp hmem).1 (1 : Rᵐᵒᵖ) (zero_mul 1)))
  have hden_op : OreLocalization.IsLeftDenominatorSet (R⁰).op := by
    have heq : (R⁰).op = (Rᵐᵒᵖ)⁰ := by
      ext x
      rcases MulOpposite.op_surjective x with ⟨r, rfl⟩
      exact (OreLocalization.mem_nonZeroDivisors_mulOpposite_iff (A := R)).symm
    rw [heq]
    exact OreLocalization.isLeftDenominatorSet_iff_nonempty_oreSet.mpr ⟨h0, ⟨hOre⟩⟩
  exact ⟨hsat,
    OreLocalization.isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mpr hden_op,
    Q, inferInstance, h, hh, hss, hart, hart_op⟩

/-- **Goldie's First Theorem (right converse)**: any ring admitting a semisimple right Ore
localization at `R⁰` is a semiprime right Goldie ring. -/
theorem isSemiprimeRing_and_isRightGoldieRing_of_isRightOreLocalization
    {R : Type*} {Q : Type*} [Ring R] [Ring Q] [hss : IsSemisimpleRing Q] {h : R →+* Q}
    (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsSemiprimeRing R ∧ IsRightGoldieRing R := by
  have _ : IsSemisimpleRing Qᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
  have ⟨hsp_op, hG_op⟩ := isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
    ((isRightOreLocalization_op_iff h).mp hh)
  exact ⟨isSemiprimeRing_mulOpposite_iff.mp hsp_op,
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr hG_op⟩

/-- **Goldie's First Theorem (right bidirectional characterization)**: a ring `R` is semiprime
right Goldie if and only if it admits a right Ore localization at `R⁰` into a semisimple Artinian
ring. -/
theorem isSemiprimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization
    {R : Type u} [Ring R] :
    IsSemiprimeRing R ∧ IsRightGoldieRing R ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSemisimpleRing Q := by
  refine ⟨fun ⟨hsp, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, _⟩ ↦
    isSemiprimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh⟩
  obtain ⟨_, _, Q, _, h, hh, hss, _, _⟩ := semiprimeRightGoldie_artinianQuotient (R := R) hG
  exact ⟨Q, inferInstance, h, hh, hss⟩

/-- **Goldie's Second Theorem (right form with Wedderburn--Artin matrix decomposition)**: for any
prime right Goldie ring `R`, `R⁰` is a right Ore and right denominator set, and `R` admits a right
Ore localization `h : R →+* Q` at `R⁰` where `Q` is simple, left and right Artinian, and
isomorphic to `Matrix (Fin n) (Fin n) D` for some `n ≥ 1` and division ring `D`. -/
theorem primeRightGoldie_simpleArtinian_matrixQuotient
    {R : Type u} [Ring R] [hp : IsPrimeRing R] (hG : IsRightGoldieRing R) :
    OreLocalization.SatisfiesRightOre R⁰ ∧
      OreLocalization.IsRightDenominatorSet R⁰ ∧
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧
        IsSimpleRing Q ∧ IsArtinianRing Q ∧ IsArtinianRing Qᵐᵒᵖ ∧
        ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
          Nonempty (Q ≃+* Matrix (Fin n) (Fin n) D) := by
  have _ : Nontrivial R := IsPrimeRing.instNontrivial
  have _ : IsSemiprimeRing R := IsPrimeRing.toIsSemiprimeRing
  have hp_op : IsPrimeRing Rᵐᵒᵖ := isPrimeRing_mulOpposite_iff.mpr hp
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := IsPrimeRing.toIsSemiprimeRing
  let hOre : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hsp_op.oreSetLeftGoldie hG_op
  let _ : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hOre
  have ⟨hsimp_op, _⟩ := hp_op.isSimpleRing_and_isArtinianRing_goldieQuotient hG_op
  have hsimp : IsSimpleRing (rightGoldieQuotient R) := isSimpleRing_mulOpposite_iff.mpr hsimp_op
  have hss_op : IsSemisimpleRing (GoldieQuotient Rᵐᵒᵖ) :=
    hsp_op.isSemisimpleRing_goldieQuotient hG_op
  have hss : IsSemisimpleRing (rightGoldieQuotient R) :=
    isSemisimpleRing_mulOpposite_iff.mpr hss_op
  have hart : IsArtinianRing (rightGoldieQuotient R) := inferInstance
  have hart_op : IsArtinianRing (rightGoldieQuotient R)ᵐᵒᵖ :=
    have : IsSemisimpleRing (rightGoldieQuotient R)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
    inferInstance
  have hmat := IsSimpleRing.exists_ringEquiv_matrix_divisionRing (rightGoldieQuotient R)
  obtain ⟨hsat, hden, _, _, _, _, _, _, _⟩ :=
    semiprimeRightGoldie_oreSet_artinianQuotient (R := R) hG
  exact ⟨hsat, hden, rightGoldieQuotient R, inferInstance, rightNumeratorHom R,
    isRightOreLocalization_rightNumeratorHom R, hsimp, hart, hart_op, hmat⟩

/-- **Goldie's Second Theorem (right converse)**: any ring admitting a simple Artinian right Ore
localization at `R⁰` is a prime right Goldie ring. -/
theorem isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization
    {R : Type*} {Q : Type*} [Ring R] [Ring Q] [hsimp : IsSimpleRing Q] [hart : IsArtinianRing Q]
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsPrimeRing R ∧ IsRightGoldieRing R := by
  have hss : IsSemisimpleRing Q := (isSimpleRing_isArtinianRing_iff.mp ⟨hsimp, hart⟩).1
  have _ : IsSemisimpleRing Qᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
  have _ : IsSimpleRing Qᵐᵒᵖ := isSimpleRing_mulOpposite_iff.mpr hsimp
  have _ : IsArtinianRing Qᵐᵒᵖ := inferInstance
  have ⟨hp_op, hG_op⟩ := isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
    ((isRightOreLocalization_op_iff h).mp hh)
  exact ⟨isPrimeRing_mulOpposite_iff.mp hp_op,
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr hG_op⟩

/-- **Goldie's Second Theorem (right bidirectional characterization)**: a ring `R` is prime right
Goldie if and only if it admits a right Ore localization at `R⁰` into a simple Artinian ring. -/
theorem isPrimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization
    {R : Type u} [Ring R] :
    IsPrimeRing R ∧ IsRightGoldieRing R ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSimpleRing Q ∧ IsArtinianRing Q := by
  refine ⟨fun ⟨_, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, _, _⟩ ↦
    isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh⟩
  obtain ⟨_, _, Q, _, h, hh, hsimp, hart, _, _⟩ :=
    primeRightGoldie_simpleArtinian_matrixQuotient (R := R) hG
  exact ⟨Q, inferInstance, h, hh, hsimp, hart⟩

end RightGoldieQuotientAndSemiprimePrime

section Witnesses

/-! ### 4. Positive and Negative Non-Vacuity Witnesses -/

private noncomputable def matrixTwoIntRowIdeal (i₀ : Fin 2) :
    Submodule (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | ∀ i j, i ≠ i₀ → A i j = 0}
  add_mem' ha hb i j hi := by simp [ha i j hi, hb i j hi]
  zero_mem' i j _ := by simp
  smul_mem' B A hA i j hi := by
    change (A * B.unop) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hA i 0 hi, hA i 1 hi]

private lemma isUniformRightIdeal_matrixTwoIntRowIdeal (i₀ : Fin 2) :
    IsUniformRightIdeal (Matrix (Fin 2) (Fin 2) ℤ) (matrixTwoIntRowIdeal i₀) := by
  rw [isUniformRightIdeal_iff_inf_ne_bot]
  refine ⟨?_, fun J K hJI hKI hJ hK hbot ↦ ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨Matrix.single i₀ 0 1, fun i j hi ↦ ?_, fun h0 ↦ ?_⟩
    · simp [Matrix.single, hi.symm]
    · have h1 := congr_fun (congr_fun h0 i₀) 0
      simp [Matrix.single] at h1
  · obtain ⟨A, hAJ, hA0⟩ := (Submodule.ne_bot_iff J).mp hJ
    obtain ⟨B, hBK, hB0⟩ := (Submodule.ne_bot_iff K).mp hK
    have hA_row : ∃ j₀ : Fin 2, A i₀ j₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hA0
      ext i j
      by_cases hi : i = i₀
      · subst hi; exact hnone j
      · exact hJI hAJ i j hi
    have hB_row : ∃ j₁ : Fin 2, B i₀ j₁ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hB0
      ext i j
      by_cases hi : i = i₀
      · subst hi; exact hnone j
      · exact hKI hBK i j hi
    rcases hA_row with ⟨j₀, hj₀⟩
    rcases hB_row with ⟨j₁, hj₁⟩
    let E_A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single j₀ 0 (B i₀ j₁)
    let E_B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single j₁ 0 (A i₀ j₀)
    have hAE : A * E_A = Matrix.single i₀ 0 (A i₀ j₀ * B i₀ j₁) := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = 0
        · subst hj
          fin_cases j₀ <;> simp [E_A]
        · simp [E_A, Ne.symm hj]
      · simp [E_A, Matrix.single_apply, hJI hAJ i 0 hi, hJI hAJ i 1 hi, Ne.symm hi]
    have hBE : B * E_B = Matrix.single i₀ 0 (A i₀ j₀ * B i₀ j₁) := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = 0
        · subst hj
          fin_cases j₁ <;> simp [E_B, mul_comm]
        · simp [E_B, Ne.symm hj]
      · simp [E_B, Matrix.single_apply, hKI hBK i 0 hi, hKI hBK i 1 hi, Ne.symm hi]
    have hmemJ : A * E_A ∈ J := J.smul_mem (MulOpposite.op E_A) hAJ
    have hmemK : A * E_A ∈ K := by
      rw [hAE, ← hBE]
      exact K.smul_mem (MulOpposite.op E_B) hBK
    have hzero : A * E_A = 0 :=
      (Submodule.mem_bot (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ).mp (hbot ▸ ⟨hmemJ, hmemK⟩)
    have h00 := congr_fun (congr_fun hzero i₀) 0
    rw [hAE] at h00
    simp only [Matrix.single_apply_same, Matrix.zero_apply] at h00
    rcases mul_eq_zero.mp h00 with h | h
    · exact hj₀ h
    · exact hj₁ h

/-- Positive non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℤ` is a prime right Goldie ring with
vanishing right singular ideal and right uniform dimension `2`. -/
theorem matrix_fin_two_int_primeRightGoldie_witness :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsRightGoldieRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      rightSingularIdeal (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ ∧
      rightUniformDim (Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
  have hp : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) := isPrimeRing_matrix_int
  have _ : IsNoetherian ℤ (Fin 2 → ℤ) := isNoetherian_pi
  have _ : IsNoetherian ℤ (Fin 2 → Fin 2 → ℤ) := isNoetherian_pi
  have hnoeth_z : IsNoetherian ℤ (Matrix (Fin 2) (Fin 2) ℤ) := by
    let e : Matrix (Fin 2) (Fin 2) ℤ ≃ₗ[ℤ] (Fin 2 → Fin 2 → ℤ) :=
      { toFun := fun A ↦ A
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := Matrix.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact isNoetherian_of_linearEquiv e.symm
  have hnoeth_op : IsNoetherian (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [← monotone_stabilizes_iff_noetherian]
    intro c
    let c' : ℕ →o Submodule ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
      { toFun := fun n ↦
          { carrier := (c n : Set (Matrix (Fin 2) (Fin 2) ℤ))
            add_mem' := fun hx hy ↦ (c n).add_mem hx hy
            zero_mem' := (c n).zero_mem
            smul_mem' := fun k _ hx ↦ zsmul_mem hx k }
        monotone' := fun m n hmn x hx ↦ c.monotone hmn hx }
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth_z c'
    refine ⟨N, fun n hn ↦ ?_⟩
    exact SetLike.ext fun x ↦ SetLike.ext_iff.mp (hN n hn) x
  have hG : IsRightGoldieRing (Matrix (Fin 2) (Fin 2) ℤ) :=
    isRightGoldieRing_of_isNoetherian_mulOpposite
  have hZ : rightSingularIdeal (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ :=
    (rightSingularIdeal_zero_essentialRegular_goldie hG).1
  have hUind : iSupIndep matrixTwoIntRowIdeal := by
    refine (iSupIndep_pair (i := (0 : Fin 2)) (j := 1) (by decide)
      fun k ↦ by fin_cases k <;> simp).mpr ?_
    rw [disjoint_iff, eq_bot_iff]
    intro A ⟨hA0, hA1⟩
    rw [Submodule.mem_bot]
    ext i j
    fin_cases i
    · exact hA1 0 j (by decide)
    · exact hA0 1 j (by decide)
  have hUtop : (⨆ i : Fin 2, matrixTwoIntRowIdeal i) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    let A₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 then A 0 j else 0
    let A₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 then A 1 j else 0
    have hA₀ : A₀ ∈ matrixTwoIntRowIdeal 0 := fun i j hi ↦ by
      simp [A₀, hi]
    have hA₁ : A₁ ∈ matrixTwoIntRowIdeal 1 := fun i j hi ↦ by
      simp [A₁, hi]
    have hsum : A = A₀ + A₁ := by
      ext i j
      fin_cases i <;> simp [A₀, A₁]
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hA₀) (Submodule.mem_iSup_of_mem 1 hA₁)
  have hUess : TauCeti.IsEssential (⨆ i : Fin 2, matrixTwoIntRowIdeal i) := by
    rw [hUtop]
    exact TauCeti.isEssential_top
  have hudim : rightUniformDim (Matrix (Fin 2) (Fin 2) ℤ) = 2 :=
    (rightUniformDim_directSumEssential_wellDefined hUind hUind
      isUniformRightIdeal_matrixTwoIntRowIdeal isUniformRightIdeal_matrixTwoIntRowIdeal
      hUess hUess).2
  exact ⟨hp, hG, hZ, hudim⟩

/-- Negative witness: in the non-semiprime ring `ZMod 4`, the right singular ideal is nonzero
(`2 ∈ rightSingularIdeal (ZMod 4)`). -/
theorem zmod_four_rightSingularIdeal_ne_bot_witness :
    (2 : ZMod 4) ∈ rightSingularIdeal (ZMod 4) ∧
      rightSingularIdeal (ZMod 4) ≠ ⊥ ∧ ¬ IsSemiprimeRing (ZMod 4) := by
  have hne : rightSingularIdeal (ZMod 4) ≠ ⊥ := by
    rw [ne_eq, rightSingularIdeal_eq_bot_iff_isRightNonsingular]
    exact Ring.not_isRightNonsingular_zmod_four
  have h2 : (2 : ZMod 4) ∈ rightSingularIdeal (ZMod 4) := by
    rw [mem_rightSingularIdeal_iff, TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    by_cases hx2 : (2 : ZMod 4) * x = 0
    · exact ⟨MulOpposite.op 1, by simpa using hx2,
        by simpa [MulOpposite.smul_eq_mul_unop] using hx⟩
    · refine ⟨MulOpposite.op 2, ?_,
        by rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]⟩
      rw [Ring.mem_rightAnnihilator]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      revert x
      decide
  exact ⟨h2, hne, not_isSemiprimeRing_zmod_four⟩

/-- Negative witness: `ℕ → ZMod 2` is semiprime and has vanishing right singular ideal, yet fails
to be right Goldie. -/
theorem pi_nat_zmod_two_not_rightGoldie_witness :
    IsSemiprimeRing (ℕ → ZMod 2) ∧
      rightSingularIdeal (ℕ → ZMod 2) = ⊥ ∧
      ¬ IsRightGoldieRing (ℕ → ZMod 2) := by
  have hsp : IsSemiprimeRing (ℕ → ZMod 2) := by
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro a ha
    ext n
    have h1 : a n * 1 * a n = 0 := congr_fun (ha 1) n
    have hz : ∀ y : ZMod 2, y * 1 * y = 0 → y = 0 := by decide
    exact hz (a n) h1
  have hZ : rightSingularIdeal (ℕ → ZMod 2) = ⊥ := by
    rw [twoSidedIdeal_eq_bot_iff]
    intro x hx
    by_contra hx0
    have hex : ∃ n : ℕ, x n ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hx0 (funext hnone)
    rcases hex with ⟨n, hxn⟩
    let e : ℕ → ZMod 2 := fun k ↦ if k = n then 1 else 0
    have he0 : e ≠ 0 := fun h ↦ by
      have hn := congr_fun h n
      simp [e] at hn
    rw [mem_rightSingularIdeal_iff, TauCeti.isEssential_iff_forall_exists_smul] at hx
    obtain ⟨r, hr_ann, hre0⟩ := hx e he0
    rw [Ring.mem_rightAnnihilator] at hr_ann
    have hrx : x * (r • e) = 0 := hr_ann x rfl
    have hre_val : (r • e) n = r.unop n := by
      simp [MulOpposite.smul_eq_mul_unop, e]
    have hxn_one : x n = 1 := by
      have hne01 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
      exact hne01 (x n) hxn
    have hrunop_zero : r.unop n = 0 := by
      have hn := congr_fun hrx n
      simp only [Pi.mul_apply, hre_val, hxn_one, one_mul, Pi.zero_apply] at hn
      exact hn
    apply hre0
    ext k
    by_cases hk : k = n
    · subst hk; simp [hre_val, hrunop_zero]
    · simp [MulOpposite.smul_eq_mul_unop, e, hk]
  exact ⟨hsp, hZ, not_isRightGoldieRing_pi_nat_zmod_two⟩

end Witnesses

end RingTheory.GKRegevGoldie


