module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.PosetHomology
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Homological Solomon–Tits Theorem and Opposite-Chamber Steinberg Basis

Following Quillen (1973, §2, Theorem 2), Borel–Serre (1973, §8), and Weibel (*The K-Book*,
Ch. IV.8–9 & V.8), this module establishes the unconditional homological Solomon–Tits vanishing
theorem (`q ≠ n - 2`), the free `ℤ`-basis of `SteinbergModuleStd F n` indexed by
`OppositeChamber F n`, and concrete `ℚ^2`, `ℚ^3` witnesses and single-chamber sharpness
counterexamples under standard Lean axioms (`\label{thm:stb-solomon-tits-steinberg-basis}` and
`\label{prop:stb-steinberg-witnesses-sharpness}`).
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

universe u v

/-! ### 1. Standard coordinate prefixes, top simplices, and adapted opposite-chamber bases -/

section AdaptedBasis
variable {F : Type u} [DivisionRing F]

theorem finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℤ)) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, Finsupp.coe_add, Pi.add_apply, ih]

theorem mem_standardSubspace_iff_high_zero {n k : ℕ} (x : Fin n → F) :
    x ∈ standardSubspace F n k ↔ ∀ i : Fin n, k ≤ i.val → x i = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : x ∈ Submodule.span F
        {v : Fin n → F | ∃ i : Fin n, i.val < k ∧ v = Pi.single i (1 : F)} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, hjk, rfl⟩
      intro i hik
      exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by omega)) 1
    | zero => exact fun _ _ ↦ rfl
    | add _ _ _ _ ih1 ih2 => exact fun i hi ↦ by simp [ih1 i hi, ih2 i hi]
    | smul _ _ _ ih => exact fun i hi ↦ by simp [ih i hi]
  · have hsum : x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        x i • Pi.single i (1 : F) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hjk : j.val < k
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hjnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjnot
          exact absurd hjk hjnot
      · rw [hx j (not_lt.mp hjk)]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hji : j ≠ i := Fin.ne_of_val_ne (by omega)
        simp [Pi.single_eq_of_ne hji]
    rw [hsum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Submodule.subset_span ⟨i, hi, rfl⟩

theorem finrank_standardSubspace_eq {n k : ℕ} (hk : k ≤ n) :
    Module.finrank F (standardSubspace F n k) = k := by
  have heq : standardSubspace F n k =
      basisSpanSubspace (Pi.basisFun F (Fin n)) (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
    change Submodule.span F _ = Submodule.span F _
    congr 1
    ext v
    simp [Pi.basisFun_apply, eq_comm]
  rw [heq, finrank_basisSpanSubspace_card]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij
      (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
  rw [hcard, Finset.card_fin]

theorem strictMono_nat_add_le {m : ℕ} {g : Fin m → ℕ} (hg : StrictMono g) {a b : Fin m}
    (hab : a ≤ b) : g a + (b.val - a.val) ≤ g b := by
  suffices h : ∀ d : ℕ, ∀ x y : Fin m, x ≤ y → y.val - x.val = d → g x + d ≤ g y from
    h (b.val - a.val) a b hab rfl
  intro d
  induction d with
  | zero =>
    intro x y hxy hd
    have hxy' : x.val ≤ y.val := hxy
    have hxeqy : x = y := Fin.ext (by omega)
    subst hxeqy
    omega
  | succ d ih =>
    intro x y hxy hd
    have hxy' : x.val ≤ y.val := hxy
    let y' : Fin m := ⟨y.val - 1, by omega⟩
    have hle_y' : x ≤ y' := show x.val ≤ y.val - 1 by omega
    have hlt_y' : y' < y := show y.val - 1 < y.val by omega
    have h1 := ih x y' hle_y' (show y.val - 1 - x.val = d by omega)
    have h2 := hg hlt_y'
    omega

theorem isEmpty_chainSimplex_properSubspacePoset {n q : ℕ} (hq : n ≤ q + 1) :
    IsEmpty (ChainSimplex (ProperSubspacePoset F n) q) := by
  refine ⟨fun c ↦ ?_⟩
  let g : Fin (q + 1) → ℕ := fun i ↦ (c i).subspaceRank
  have hg : StrictMono g := ProperSubspace.subspaceRank_strictMono.comp c.strictMono'
  have h0 : 1 ≤ g 0 := (c 0).one_le_subspaceRank
  have hstep : g 0 + q ≤ g (Fin.last q) := by
    simpa using strictMono_nat_add_le hg (Fin.zero_le (Fin.last q))
  have htop : g (Fin.last q) < n := by
    simpa [g, Module.finrank_eq_card_basis (Pi.basisFun F (Fin n))] using
      (c (Fin.last q)).subspaceRank_lt_finrank
  omega

/-- Equivalence between `CompleteFlag F (Fin n → F) n` and top `(n - 2)`-simplices. -/
noncomputable def completeFlagEquivChainSimplex {n : ℕ} (hn : 2 ≤ n) :
    CompleteFlag F (Fin n → F) n ≃ ChainSimplex (ProperSubspacePoset F n) (n - 2) where
  toFun C := ⟨fun k ↦ C.flag ⟨k.val, by omega⟩,
    fun a b hab ↦ C.strictMono_flag (show (⟨a.val, _⟩ : Fin (n - 1)) < ⟨b.val, _⟩ from hab)⟩
  invFun c :=
    { flag := fun j ↦ c ⟨j.val, by omega⟩
      strictMono_flag := fun a b hab ↦
        c.strictMono' (show (⟨a.val, _⟩ : Fin ((n - 2) + 1)) < ⟨b.val, _⟩ from hab)
      finrank_flag := fun j ↦ by
        let g : Fin ((n - 2) + 1) → ℕ := fun i ↦ (c i).subspaceRank
        have hg : StrictMono g := ProperSubspace.subspaceRank_strictMono.comp c.strictMono'
        let k : Fin ((n - 2) + 1) := ⟨j.val, by omega⟩
        have h0 : 1 ≤ g 0 := (c 0).one_le_subspaceRank
        have hlo : g 0 + j.val ≤ g k := by
          simpa [k] using strictMono_nat_add_le hg (Fin.zero_le k)
        have hhi : g k + (n - 2 - j.val) ≤ g (Fin.last (n - 2)) := by
          simpa [k] using strictMono_nat_add_le hg (Fin.le_last k)
        have htop : g (Fin.last (n - 2)) < n := by
          simpa [g, Module.finrank_eq_card_basis (Pi.basisFun F (Fin n))] using
            (c (Fin.last (n - 2))).subspaceRank_lt_finrank
        rw [properSubspace_toSubmodule_eq, ← ProperSubspace.subspaceRank_def]
        change g k = j.val + 1
        omega }
  left_inv C := CompleteFlag.ext (funext fun _ ↦ rfl)
  right_inv c := ChainSimplex.ext (funext fun _ ↦ rfl)

@[simp]
theorem completeFlagEquivChainSimplex_apply {n : ℕ} (hn : 2 ≤ n)
    (C : CompleteFlag F (Fin n → F) n) (k : Fin ((n - 2) + 1)) :
    completeFlagEquivChainSimplex hn C k = C.flag ⟨k.val, by omega⟩ := rfl

@[simp]
theorem completeFlagEquivChainSimplex_symm_flag {n : ℕ} (hn : 2 ≤ n)
    (c : ChainSimplex (ProperSubspacePoset F n) (n - 2)) (j : Fin (n - 1)) :
    ((completeFlagEquivChainSimplex hn).symm c).flag j = c ⟨j.val, by omega⟩ := rfl

/-- Identification of `SteinbergModuleStd F n` (`2 ≤ n`) with top cycles `Z_{n-2}(T_n(F))`. -/
noncomputable def steinbergStdCycleEquiv {n : ℕ} (hn : 2 ≤ n) :
    SteinbergModuleStd F n ≃ₗ[ℤ] posetCycles (ProperSubspacePoset F n) (n - 2) :=
  (SteinbergModule.equivReducedHomology hn).trans
    (Submodule.quotEquivOfEqBot _ (eq_bot_iff.mpr fun ⟨z, hz⟩ hmem ↦ by
      rw [Submodule.mem_comap, mem_posetBoundaries_iff] at hmem
      rcases hmem with ⟨y, hyz⟩
      have hy : y = 0 := Finsupp.ext fun d ↦
        (isEmpty_chainSimplex_properSubspacePoset (F := F) (n := n) (q := (n - 2) + 1)
          (by omega)).false d |>.elim
      rw [hy, map_zero] at hyz
      exact Subtype.ext hyz.symm))

theorem steinbergStdCycleEquiv_apartmentClass {n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin n) F (Fin n → F)) :
    steinbergStdCycleEquiv hn (apartmentClass hn b) =
      ⟨apartmentCycle hn b, apartmentCycle_mem_posetCycles hn b⟩ := by
  rw [steinbergStdCycleEquiv, LinearEquiv.trans_apply, equivReducedHomology_apartmentClass,
    Submodule.quotEquivOfEqBot_apply_mk]

theorem opposite_sup_eq_top {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) {r : ℕ}
    (hr : r < n - 1) :
    standardSubspace F n (n - 1 - r) ⊔ (C.1.flag ⟨r, hr⟩).toSubmodule = ⊤ := by
  refine Submodule.eq_of_le_of_finrank_eq le_top ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (standardSubspace F n (n - 1 - r)) (C.1.flag ⟨r, hr⟩).toSubmodule
  have hdisj : standardSubspace F n (n - 1 - r) ⊓ (C.1.flag ⟨r, hr⟩).toSubmodule = ⊥ :=
    disjoint_iff.mp (C.2 ⟨r, hr⟩)
  rw [hdisj, finrank_bot, add_zero, finrank_standardSubspace_eq (by omega),
    C.1.finrank_flag ⟨r, hr⟩] at hsum
  dsimp only at hsum
  rw [hsum, finrank_top, Module.finrank_eq_card_basis (Pi.basisFun F (Fin n)), Fintype.card_fin]
  omega

theorem opposite_single_mem_sup {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) {r : ℕ}
    (hr : r < n - 1) :
    Pi.single (⟨n - 1 - r, by omega⟩ : Fin n) (1 : F) ∈
      standardSubspace F n (n - 1 - r) ⊔ (C.1.flag ⟨r, hr⟩).toSubmodule := by
  rw [opposite_sup_eq_top hn C hr]
  exact Submodule.mem_top

/-- `r`-th unitriangular vector in `W_r ∩ (e_{n-1-r} + U_{n-1-r})` adapted to `C`. -/
noncomputable def oppositeAdaptedVec {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) (r : Fin n) :
    Fin n → F :=
  if hr : r.val < n - 1 then
    (Submodule.mem_sup.mp (opposite_single_mem_sup hn C hr)).choose_spec.2.choose
  else Pi.single (⟨0, by omega⟩ : Fin n) (1 : F)

theorem oppositeAdaptedVec_diag_and_above {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n)
    (r : Fin n) :
    oppositeAdaptedVec hn C r ⟨n - 1 - r.val, by omega⟩ = 1 ∧
      (∀ i : Fin n, n - 1 - r.val < i.val → oppositeAdaptedVec hn C r i = 0) ∧
      (∀ hr : r.val < n - 1, oppositeAdaptedVec hn C r ∈ (C.1.flag ⟨r.val, hr⟩).toSubmodule) := by
  by_cases hr : r.val < n - 1
  · dsimp only [oppositeAdaptedVec]
    simp only [hr, ↓reduceDIte]
    let hmem := opposite_single_mem_sup hn C hr
    have hu := (Submodule.mem_sup.mp hmem).choose_spec.1
    have hv := (Submodule.mem_sup.mp hmem).choose_spec.2.choose_spec.1
    have huv := (Submodule.mem_sup.mp hmem).choose_spec.2.choose_spec.2
    refine ⟨?_, fun i hi ↦ ?_, fun _ ↦ hv⟩
    · have hu0 := (mem_standardSubspace_iff_high_zero _).mp hu
        ⟨n - 1 - r.val, by omega⟩ (le_refl _)
      have heq := congrFun huv ⟨n - 1 - r.val, by omega⟩
      simp only [Pi.add_apply, hu0, zero_add, Pi.single_eq_same] at heq
      exact heq
    · have hu0 := (mem_standardSubspace_iff_high_zero _).mp hu i (by omega)
      have heq := congrFun huv i
      have hne : i ≠ ⟨n - 1 - r.val, by omega⟩ := Fin.ne_of_val_ne (by
        change i.val ≠ n - 1 - r.val
        omega)
      simp only [Pi.add_apply, hu0, zero_add, Pi.single_eq_of_ne hne] at heq
      exact heq
  · have hr_eq : n - 1 - r.val = 0 := by omega
    dsimp only [oppositeAdaptedVec]
    simp only [hr, ↓reduceDIte]
    refine ⟨?_, fun i hi ↦ ?_, fun hfalse ↦ False.elim hfalse⟩
    · have hidx : (⟨n - 1 - r.val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hr_eq
      rw [hidx, Pi.single_eq_same]
    · have hne : i ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by
        change i.val ≠ 0
        omega)
      exact Pi.single_eq_of_ne hne 1

/-- Canonical unitriangular `F`-basis `b_C` adapted to an opposite chamber `C : OppositeChamber F n`
(`\label{thm:stb-solomon-tits-steinberg-basis}`). -/
noncomputable def oppositeAdaptedBasis {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) :
    Module.Basis (Fin n) F (Fin n → F) :=
  basisOfLinearIndependentOfCardEqFinrank' (oppositeAdaptedVec hn C)
    (Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      suffices hall : ∀ m : ℕ, (hm : m < n) → g ⟨m, hm⟩ = 0 from fun r ↦ hall r.val r.isLt
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let idx : Fin n := ⟨n - 1 - m, by omega⟩
        have hval : (∑ r : Fin n, g r • oppositeAdaptedVec hn C r) idx = 0 := by
          rw [hg]
          rfl
        rw [Finset.sum_apply, Finset.sum_eq_single ⟨m, hm⟩] at hval
        · simp only [Pi.smul_apply, smul_eq_mul] at hval
          rw [show idx = ⟨n - 1 - (⟨m, hm⟩ : Fin n).val, by omega⟩ from rfl,
            (oppositeAdaptedVec_diag_and_above hn C ⟨m, hm⟩).1, mul_one] at hval
          exact hval
        · intro r _ hrm
          rcases lt_trichotomy r.val m with hlt | heq | hgt
          · simp [ih r.val hlt r.isLt]
          · exact absurd (Fin.ext heq) hrm
          · have hv0 := (oppositeAdaptedVec_diag_and_above hn C r).2.1 idx (by
              dsimp only [idx]
              omega)
            simp [hv0]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot)
    (by rw [Module.finrank_eq_card_basis (Pi.basisFun F (Fin n))])

@[simp]
theorem oppositeAdaptedBasis_apply {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) (r : Fin n) :
    oppositeAdaptedBasis hn C r = oppositeAdaptedVec hn C r := by
  rw [oppositeAdaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem basisFlagSimplex_oppositeAdaptedBasis_one {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) :
    basisFlagSimplex hn (oppositeAdaptedBasis hn C) 1 = completeFlagEquivChainSimplex hn C.1 := by
  refine ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_)
  rw [← properSubspace_toSubmodule_eq, ← properSubspace_toSubmodule_eq,
    basisFlagSimplex_toSubmodule, completeFlagEquivChainSimplex_apply]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [basisSpanSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [Finset.mem_coe, mem_prefixFinset_iff] at hr
    rcases hr with ⟨a, ha, rfl⟩
    rw [Equiv.Perm.one_apply, oppositeAdaptedBasis_apply]
    exact C.1.strictMono_flag.monotone
      (show (⟨a.val, by omega⟩ : Fin (n - 1)) ≤ ⟨k.val, by omega⟩ from ha)
      ((oppositeAdaptedVec_diag_and_above hn C a).2.2 (by omega))
  · rw [finrank_basisSpanSubspace_card, card_prefixFinset 1 (by omega),
      C.1.finrank_flag ⟨k.val, by omega⟩]

theorem eq_one_of_isOpposite_oppositeAdaptedBasis {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n)
    {σ : Equiv.Perm (Fin n)}
    (hopp : IsOppositeToStandard F n
      ((completeFlagEquivChainSimplex hn).symm
        (basisFlagSimplex hn (oppositeAdaptedBasis hn C) σ))) :
    σ = 1 := by
  have hle : ∀ j : Fin n, j.val < n - 1 → (σ j).val ≤ j.val := by
    intro j hj
    by_contra hgt
    rw [not_le] at hgt
    have hv_std : oppositeAdaptedBasis hn C (σ j) ∈ standardSubspace F n (n - 1 - j.val) := by
      rw [oppositeAdaptedBasis_apply, mem_standardSubspace_iff_high_zero]
      intro i hi
      exact (oppositeAdaptedVec_diag_and_above hn C (σ j)).2.1 i (by omega)
    have hv_flag : oppositeAdaptedBasis hn C (σ j) ∈
        (basisFlagSimplex hn (oppositeAdaptedBasis hn C) σ ⟨j.val, by omega⟩).toSubmodule := by
      rw [basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span]
      refine Submodule.subset_span ⟨σ j, ?_, rfl⟩
      rw [Finset.mem_coe, mem_prefixFinset_iff]
      exact ⟨j, le_refl _, rfl⟩
    have hdisj := hopp ⟨j.val, hj⟩
    rw [completeFlagEquivChainSimplex_symm_flag] at hdisj
    have hzero := Submodule.disjoint_def.mp hdisj _ hv_std hv_flag
    exact (oppositeAdaptedBasis hn C).linearIndependent.ne_zero (σ j) hzero
  suffices hall : ∀ m : ℕ, (hm : m < n) → (σ ⟨m, hm⟩).val = m by
    ext j
    exact hall j.val j.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hlt_top : m < n - 1
    · have hle_m := hle ⟨m, hm⟩ hlt_top
      by_contra hne
      have hlt_m : (σ ⟨m, hm⟩).val < m := Nat.lt_of_le_of_ne hle_m hne
      let k : Fin n := σ ⟨m, hm⟩
      have hsk : σ k = k := Fin.ext (ih k.val hlt_m k.isLt)
      have hkval : k.val = m := congrArg Fin.val (σ.injective hsk)
      omega
    · by_contra hne
      have hlt_m : (σ ⟨m, hm⟩).val < m := by
        have hlt_n := (σ ⟨m, hm⟩).isLt
        omega
      let k : Fin n := σ ⟨m, hm⟩
      have hsk : σ k = k := Fin.ext (ih k.val hlt_m k.isLt)
      have hkval : k.val = m := congrArg Fin.val (σ.injective hsk)
      omega

/-- Restriction of `(n - 2)`-chains to coefficients on `OppositeChamber F n`. -/
noncomputable def oppositeChamberChainCoord {n : ℕ} (hn : 2 ≤ n) :
    PosetChain (ProperSubspacePoset F n) (n - 2) →ₗ[ℤ] (OppositeChamber F n →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun c ↦
    if hopp : IsOppositeToStandard F n ((completeFlagEquivChainSimplex hn).symm c) then
      Finsupp.single (⟨(completeFlagEquivChainSimplex hn).symm c, hopp⟩ : OppositeChamber F n) 1
    else 0

theorem oppositeChamberChainCoord_apply {n : ℕ} (hn : 2 ≤ n)
    (z : PosetChain (ProperSubspacePoset F n) (n - 2)) (C : OppositeChamber F n) :
    oppositeChamberChainCoord hn z C = z (completeFlagEquivChainSimplex hn C.1) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single c a =>
    simp only [oppositeChamberChainCoord, Finsupp.linearCombination_single]
    by_cases hce : c = completeFlagEquivChainSimplex hn C.1
    · subst hce
      have hoppC : IsOppositeToStandard F n
          ((completeFlagEquivChainSimplex hn).symm (completeFlagEquivChainSimplex hn C.1)) := by
        rw [Equiv.symm_apply_apply]
        exact C.2
      simp only [hoppC, ↓reduceDIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same]
      have hCeq : (⟨(completeFlagEquivChainSimplex hn).symm
          (completeFlagEquivChainSimplex hn C.1), hoppC⟩ : OppositeChamber F n) = C :=
        Subtype.ext (Equiv.symm_apply_apply _ C.1)
      rw [hCeq, Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hce)]
      split_ifs with hopp
      · have hne : (⟨(completeFlagEquivChainSimplex hn).symm c, hopp⟩ : OppositeChamber F n) ≠ C :=
          fun h ↦ hce ((Equiv.symm_apply_eq _).mp (congrArg Subtype.val h))
        rw [Finsupp.coe_smul, Pi.smul_apply]
        exact smul_eq_zero_of_right a (Finsupp.single_eq_of_ne (Ne.symm hne))
      · simp

/-- Coordinate linear map `SteinbergModuleStd F n →ₗ[ℤ] (OppositeChamber F n →₀ ℤ)`. -/
noncomputable def oppositeChamberCoord {n : ℕ} (hn : 2 ≤ n) :
    SteinbergModuleStd F n →ₗ[ℤ] (OppositeChamber F n →₀ ℤ) :=
  (oppositeChamberChainCoord hn).comp
    ((posetCycles (ProperSubspacePoset F n) (n - 2)).subtype.comp
      (steinbergStdCycleEquiv hn).toLinearMap)

theorem oppositeChamberCoord_apartmentClass {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) :
    oppositeChamberCoord hn (apartmentClass hn (oppositeAdaptedBasis hn C)) =
      Finsupp.single C 1 := by
  classical
  ext C'
  simp only [oppositeChamberCoord, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, steinbergStdCycleEquiv_apartmentClass, Submodule.coe_subtype,
    oppositeChamberChainCoord_apply, apartmentCycle_eq_sum]
  rw [finsupp_sum_apply]
  by_cases hCC : C' = C
  · subst hCC
    rw [Finsupp.single_eq_same, Finset.sum_eq_single 1]
    · rw [basisFlagSimplex_oppositeAdaptedBasis_one, map_one, Units.val_one, one_smul,
        Finsupp.single_eq_same]
    · intro σ _ hσ1
      have hne : basisFlagSimplex hn (oppositeAdaptedBasis hn C') σ ≠
          completeFlagEquivChainSimplex hn C'.1 := fun heq ↦
        hσ1 (eq_one_of_isOpposite_oppositeAdaptedBasis hn C' (by
          rw [heq, Equiv.symm_apply_apply]
          exact C'.2))
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finsupp.single_eq_of_ne hCC]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : basisFlagSimplex hn (oppositeAdaptedBasis hn C) σ ≠
        completeFlagEquivChainSimplex hn C'.1 := by
      intro heq
      have hσ1 : σ = 1 := eq_one_of_isOpposite_oppositeAdaptedBasis hn C (by
        rw [heq, Equiv.symm_apply_apply]
        exact C'.2)
      subst hσ1
      rw [basisFlagSimplex_oppositeAdaptedBasis_one] at heq
      exact hCC (Subtype.ext ((completeFlagEquivChainSimplex hn).injective heq).symm)
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

end AdaptedBasis

/-! ### 2. Conical subposet contraction, hyperplane links, and Solomon–Tits induction -/

/-- Subposet of `ProperSubspacePoset F n` of subspaces not complementary to `U_1 = F e_0`. -/
abbrev NonOppSubposet (F : Type u) [DivisionRing F] (n : ℕ) : Type u :=
  {W : ProperSubspacePoset F n // ¬ IsCompl (standardSubspace F n 1) W.toSubmodule}

/-- Hyperplanes in `ProperSubspacePoset F n` complementary to `U_1 = F e_0`. -/
abbrev OppHyperplane (F : Type u) [DivisionRing F] (n : ℕ) : Type u :=
  {H : ProperSubspacePoset F n // IsCompl (standardSubspace F n 1) H.toSubmodule}

/-- Tail coordinate projection `(Fin (m + 1) → F) →ₗ[F] (Fin m → F)` forgetting index `0`. -/
def tailProj (F : Type u) [DivisionRing F] (m : ℕ) : (Fin (m + 1) → F) →ₗ[F] (Fin m → F) where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section SolomonTits
variable {F : Type u} [DivisionRing F]

/-- Standard coordinate line `U_1 = F e_0` as an element of `ProperSubspacePoset F n` (`2 ≤ n`). -/
noncomputable def stdLineProper {n : ℕ} (hn : 2 ≤ n) : ProperSubspacePoset F n :=
  ⟨standardSubspace F n 1, by
    have hfr := finrank_standardSubspace_eq (F := F) (n := n) (k := 1) (by omega)
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · rw [hbot, finrank_bot] at hfr
      omega
    · rw [htop, finrank_top, Module.finrank_eq_card_basis (Pi.basisFun F (Fin n)),
        Fintype.card_fin] at hfr
      omega⟩

@[simp]
theorem stdLineProper_toSubmodule {n : ℕ} (hn : 2 ≤ n) :
    (stdLineProper (F := F) hn).toSubmodule = standardSubspace F n 1 := rfl

theorem eq_of_le_stdLine_of_ne_bot {n : ℕ} (hn : 2 ≤ n) {U : Submodule F (Fin n → F)}
    (hle : U ≤ standardSubspace F n 1) (hne : U ≠ ⊥) :
    U = standardSubspace F n 1 := by
  have hpos : 1 ≤ Module.finrank F U := by
    rw [Nat.succ_le_iff, Module.finrank_pos_iff]
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hx0 : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U) 0)
    rw [hx0]
    exact Submodule.zero_mem ⊥
  have hle_fr := Submodule.finrank_mono hle
  have hfr1 := finrank_standardSubspace_eq (F := F) (n := n) (k := 1) (by omega)
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

theorem not_isCompl_stdLine_iff {n : ℕ} (hn : 2 ≤ n) (W : ProperSubspacePoset F n) :
    ¬ IsCompl (standardSubspace F n 1) W.toSubmodule ↔
      standardSubspace F n 1 ⊔ W.toSubmodule ≠ ⊤ := by
  refine ⟨fun hnot hsup ↦ hnot ⟨?_, codisjoint_iff.mpr hsup⟩,
    fun hne hc ↦ hne (codisjoint_iff.mp hc.codisjoint)⟩
  rw [disjoint_iff]
  by_contra hinf
  have heq := eq_of_le_stdLine_of_ne_bot hn
    (inf_le_left : standardSubspace F n 1 ⊓ W.toSubmodule ≤ _) hinf
  have hsub : standardSubspace F n 1 ≤ W.toSubmodule := heq ▸ inf_le_right
  have hwt : W.toSubmodule = ⊤ := (sup_eq_right.mpr hsub).symm.trans hsup
  rw [properSubspace_toSubmodule_eq] at hwt
  exact W.ne_top hwt

theorem subsingleton_reducedPosetHomology_nonOppSubposet {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Subsingleton (ReducedPosetHomology (NonOppSubposet F n) q) := by
  let q₀ : NonOppSubposet F n := ⟨stdLineProper hn,
    (not_isCompl_stdLine_iff hn _).mpr (by
      rw [stdLineProper_toSubmodule, sup_idem]
      exact (stdLineProper hn).ne_top)⟩
  let f : NonOppSubposet F n →o NonOppSubposet F n :=
    { toFun := fun W ↦ ⟨⟨standardSubspace F n 1 ⊔ W.1.toSubmodule,
        ⟨fun hbot ↦ (stdLineProper hn).ne_bot (le_bot_iff.mp (hbot ▸ le_sup_left)),
          (not_isCompl_stdLine_iff hn W.1).mp W.2⟩⟩,
        (not_isCompl_stdLine_iff hn _).mpr (by
          rw [ProperSubspace.toSubmodule_mk, ← sup_assoc, sup_idem]
          exact (not_isCompl_stdLine_iff hn W.1).mp W.2)⟩
      monotone' := fun W₁ W₂ hle ↦
        Subtype.mk_le_mk.mpr (ProperSubspace.mk_le_mk.mpr
          (sup_le_sup_left (ProperSubspace.le_iff.mp hle) _)) }
  exact subsingleton_reducedPosetHomology_of_conical q₀ f
    (fun W ↦ ⟨Subtype.mk_le_mk.mpr (ProperSubspace.le_iff.mpr le_sup_right),
      Subtype.mk_le_mk.mpr (ProperSubspace.le_iff.mpr le_sup_left)⟩) q

theorem not_lt_of_oppHyperplane {n : ℕ} (hn : 2 ≤ n) (H : OppHyperplane F n)
    (W : ProperSubspacePoset F n) : ¬ H.1 < W := by
  intro hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (standardSubspace F n 1) H.1.toSubmodule
  rw [codisjoint_iff.mp H.2.codisjoint, disjoint_iff.mp H.2.disjoint, finrank_top, finrank_bot,
    add_zero, Module.finrank_eq_card_basis (Pi.basisFun F (Fin n)), Fintype.card_fin,
    finrank_standardSubspace_eq (by omega)] at hsum
  have hlt_fr := ProperSubspace.subspaceRank_strictMono hlt
  have htop : W.subspaceRank < n := by
    simpa [Module.finrank_eq_card_basis (Pi.basisFun F (Fin n))] using W.subspaceRank_lt_finrank
  rw [ProperSubspace.subspaceRank_def, ← properSubspace_toSubmodule_eq] at hlt_fr
  omega

/-- Order isomorphism between the lower link `{W // W < H}` and `ProperSubspace F H`. -/
def lowerLinkSubspaceOrderIso {V : Type v} [AddCommGroup V] [Module F V]
    (H : ProperSubspace F V) :
    {W : ProperSubspace F V // W < H} ≃o ProperSubspace F H.1 where
  toFun W := ⟨W.1.1.comap H.1.subtype, by
    have hmap : (W.1.1.comap H.1.subtype).map H.1.subtype = W.1.1 := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, (ProperSubspace.lt_iff.mp W.2).le hx⟩, hx, rfl⟩⟩
    refine ⟨fun hbot ↦ W.1.ne_bot ?_, fun htop ↦ W.2.ne ?_⟩
    · rw [← hmap, hbot, Submodule.map_bot]
    · apply ProperSubspace.ext
      rw [← hmap, htop]
      ext x
      simp⟩
  invFun U := ⟨⟨U.1.map H.1.subtype, by
      have hcomap := Submodule.comap_map_eq_of_injective H.1.injective_subtype U.1
      refine ⟨fun hbot ↦ U.ne_bot ?_, fun htop ↦ H.ne_top (eq_top_iff.mpr fun x _ ↦ ?_)⟩
      · rw [← hcomap, hbot, Submodule.comap_bot, Submodule.ker_subtype]
      · rcases Submodule.mem_map.mp (htop ▸ Submodule.mem_top : x ∈ _) with ⟨y, -, rfl⟩
        exact y.2⟩,
    ProperSubspace.lt_iff.mpr (lt_of_le_of_ne (Submodule.map_subtype_le H.1 U.1)
      fun heq ↦ U.ne_top (by
        change U.1.map H.1.subtype = H.1 at heq
        rw [← Submodule.comap_map_eq_of_injective H.1.injective_subtype U.1, heq]
        ext y
        simp))⟩
  left_inv W := Subtype.ext (ProperSubspace.ext (by
    ext x
    change x ∈ (W.1.1.comap H.1.subtype).map H.1.subtype ↔ x ∈ W.1.1
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, (ProperSubspace.lt_iff.mp W.2).le hx⟩, hx, rfl⟩⟩))
  right_inv U := ProperSubspace.ext
    (Submodule.comap_map_eq_of_injective H.1.injective_subtype U.1)
  map_rel_iff' := by
    intro W₁ W₂
    refine ⟨fun hle ↦ ProperSubspace.le_iff.mpr fun x hx ↦ ?_,
      fun hle ↦ ProperSubspace.le_iff.mpr (Submodule.comap_mono (ProperSubspace.le_iff.mp hle))⟩
    exact ProperSubspace.le_iff.mp hle (x := ⟨x, (ProperSubspace.lt_iff.mp W₁.2).le hx⟩) hx

theorem ker_tailProj (m : ℕ) :
    LinearMap.ker (tailProj F m) = standardSubspace F (m + 1) 1 := by
  ext x
  rw [LinearMap.mem_ker, mem_standardSubspace_iff_high_zero]
  refine ⟨fun hx i hi ↦ ?_, fun hx ↦ funext fun j ↦ hx j.succ (Nat.succ_pos j.val)⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [Fin.val_zero] at hi
    omega
  · exact congrFun hx j

/-- `F`-linear equivalence `H ≃ₗ[F] (Fin m → F)` given by restricting `tailProj` to `H`. -/
noncomputable def hyperplaneEquiv {m : ℕ} (H : OppHyperplane F (m + 1)) :
    H.1.1 ≃ₗ[F] (Fin m → F) :=
  LinearEquiv.ofBijective ((tailProj F m).domRestrict H.1.1)
    ⟨fun a b hab ↦ Subtype.ext (sub_eq_zero.mp (by
        have hmem_ker : a.1 - b.1 ∈ LinearMap.ker (tailProj F m) := by
          rw [LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr hab
        rw [ker_tailProj] at hmem_ker
        have hdisj : Disjoint (standardSubspace F (m + 1) 1) H.1.1 :=
          properSubspace_toSubmodule_eq H.1 ▸ H.2.disjoint
        exact Submodule.disjoint_def.mp hdisj _ hmem_ker (sub_mem a.2 b.2))),
      fun y ↦ by
        have htop : Fin.cons (0 : F) y ∈ standardSubspace F (m + 1) 1 ⊔ H.1.1 := by
          rw [← properSubspace_toSubmodule_eq, codisjoint_iff.mp H.2.codisjoint]
          exact Submodule.mem_top
        rcases Submodule.mem_sup.mp htop with ⟨u, hu, h, hh, huh⟩
        have hu0 : tailProj F m u = 0 := LinearMap.mem_ker.mp (ker_tailProj (F := F) m ▸ hu)
        refine ⟨⟨h, hh⟩, ?_⟩
        calc
          tailProj F m h = tailProj F m (u + h) - tailProj F m u := by
            rw [map_add, add_sub_cancel_left]
          _ = tailProj F m (Fin.cons 0 y) := by rw [huh, hu0, sub_zero]
          _ = y := funext fun j ↦ @Fin.cons_succ m (fun _ ↦ F) 0 y j⟩

/-- Order isomorphism identifying `{W // W < H.1}` with `ProperSubspacePoset F m`. -/
noncomputable def lowerLinkOrderIso {m : ℕ} (H : OppHyperplane F (m + 1)) :
    {W : ProperSubspacePoset F (m + 1) // W < H.1} ≃o ProperSubspacePoset F m :=
  (lowerLinkSubspaceOrderIso H.1).trans (properSubspaceOrderIso (hyperplaneEquiv H))

theorem mem_lowerLinkOrderIso_iff {m : ℕ} (H : OppHyperplane F (m + 1))
    (W : {W : ProperSubspacePoset F (m + 1) // W < H.1}) (y : Fin m → F) :
    y ∈ (lowerLinkOrderIso H W).toSubmodule ↔ ∃ x ∈ W.1.toSubmodule, tailProj F m x = y := by
  change y ∈ (properSubspaceOrderIso (hyperplaneEquiv H)
    (lowerLinkSubspaceOrderIso H.1 W)).toSubmodule ↔ _
  rw [properSubspaceOrderIso_toSubmodule, properSubspace_toSubmodule_eq]
  change y ∈ (W.1.1.comap H.1.1.subtype).map (hyperplaneEquiv H : _ →ₗ[F] _) ↔
    ∃ x ∈ W.1.1, tailProj F m x = y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, (ProperSubspace.lt_iff.mp W.2).le hx⟩, hx, hxy⟩⟩

/-- Cone of an `r`-simplex `d` of `ProperSubspacePoset F m` with top vertex `H.1`. -/
noncomputable def coneLinkSimplex {m r : ℕ} (H : OppHyperplane F (m + 1))
    (d : ChainSimplex (ProperSubspacePoset F m) r) :
    ChainSimplex (ProperSubspacePoset F (m + 1)) (r + 1) where
  toFun := Fin.snoc (fun k : Fin (r + 1) ↦ ((lowerLinkOrderIso H).symm (d k)).1) H.1
  strictMono' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (lowerLinkOrderIso H).symm.strictMono (d.strictMono' Fin.castSucc_lt_succ)
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact ((lowerLinkOrderIso H).symm (d (Fin.last r))).2

@[simp]
theorem coneLinkSimplex_castSucc {m r : ℕ} (H : OppHyperplane F (m + 1))
    (d : ChainSimplex (ProperSubspacePoset F m) r) (k : Fin (r + 1)) :
    coneLinkSimplex H d k.castSucc = ((lowerLinkOrderIso H).symm (d k)).1 := by
  simp [coneLinkSimplex]

@[simp]
theorem coneLinkSimplex_last {m r : ℕ} (H : OppHyperplane F (m + 1))
    (d : ChainSimplex (ProperSubspacePoset F m) r) :
    coneLinkSimplex H d (Fin.last (r + 1)) = H.1 := by
  simp [coneLinkSimplex]

/-- `ℤ`-linear coning map lifting `r`-chains of `ProperSubspacePoset F m` to top vertex `H.1`. -/
noncomputable def liftLinkChain {m : ℕ} (H : OppHyperplane F (m + 1)) (r : ℕ) :
    PosetChain (ProperSubspacePoset F m) r →ₗ[ℤ]
      PosetChain (ProperSubspacePoset F (m + 1)) (r + 1) :=
  Finsupp.linearCombination ℤ (fun d ↦ Finsupp.single (coneLinkSimplex H d) 1)

/-- Lower-link truncation of an `(r + 1)`-simplex ending at `H.1`. -/
noncomputable def truncLinkSimplex {m r : ℕ} (H : OppHyperplane F (m + 1))
    (c : ChainSimplex (ProperSubspacePoset F (m + 1)) (r + 1))
    (hc : c (Fin.last (r + 1)) = H.1) :
    ChainSimplex (ProperSubspacePoset F m) r where
  toFun k := lowerLinkOrderIso H ⟨c k.castSucc, hc ▸ c.strictMono' (Fin.castSucc_lt_last k)⟩
  strictMono' _ _ hab := (lowerLinkOrderIso H).strictMono
    (c.strictMono' (Fin.castSucc_lt_castSucc_iff.mpr hab))

@[simp]
theorem truncLinkSimplex_apply {m r : ℕ} (H : OppHyperplane F (m + 1))
    (c : ChainSimplex (ProperSubspacePoset F (m + 1)) (r + 1))
    (hc : c (Fin.last (r + 1)) = H.1) (k : Fin (r + 1)) :
    truncLinkSimplex H c hc k =
      lowerLinkOrderIso H ⟨c k.castSucc, hc ▸ c.strictMono' (Fin.castSucc_lt_last k)⟩ := rfl

/-- Projection of a single `(r + 1)`-simplex onto the lower link of `H` (`0` if top `≠ H.1`). -/
noncomputable def projLinkSimplex {m r : ℕ} (H : OppHyperplane F (m + 1))
    (c : ChainSimplex (ProperSubspacePoset F (m + 1)) (r + 1)) :
    PosetChain (ProperSubspacePoset F m) r := by
  classical
  exact if hc : c (Fin.last (r + 1)) = H.1 then Finsupp.single (truncLinkSimplex H c hc) 1 else 0

/-- `ℤ`-linear projection of `(r + 1)`-chains onto the lower link of `H`. -/
noncomputable def projLinkChain {m : ℕ} (H : OppHyperplane F (m + 1)) (r : ℕ) :
    PosetChain (ProperSubspacePoset F (m + 1)) (r + 1) →ₗ[ℤ]
      PosetChain (ProperSubspacePoset F m) r :=
  Finsupp.linearCombination ℤ (projLinkSimplex H)

theorem projLinkChain_apply {m r : ℕ} (H : OppHyperplane F (m + 1))
    (z : PosetChain (ProperSubspacePoset F (m + 1)) (r + 1))
    (d : ChainSimplex (ProperSubspacePoset F m) r) :
    projLinkChain H r z d = z (coneLinkSimplex H d) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single c a =>
    simp only [projLinkChain, Finsupp.linearCombination_single, projLinkSimplex]
    by_cases hc : c (Fin.last (r + 1)) = H.1
    · simp only [hc, ↓reduceDIte, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hd : truncLinkSimplex H c hc = d
      · have hcd : c = coneLinkSimplex H d := ChainSimplex.ext (funext fun i ↦ by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
          · have hk := congrArg (lowerLinkOrderIso H).symm (congrArg (fun x ↦ x k) hd)
            rw [truncLinkSimplex_apply, OrderIso.symm_apply_apply] at hk
            rw [coneLinkSimplex_castSucc]
            exact congrArg Subtype.val hk
          · rw [coneLinkSimplex_last]
            exact hc)
        rw [hd, hcd, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hcd : c ≠ coneLinkSimplex H d := fun heq ↦ hd (ChainSimplex.ext (funext fun k ↦ by
          have hk : c k.castSucc = ((lowerLinkOrderIso H).symm (d k)).1 := by
            rw [heq, coneLinkSimplex_castSucc]
          exact (congrArg (lowerLinkOrderIso H) (Subtype.ext hk)).trans
            ((lowerLinkOrderIso H).apply_symm_apply (d k))))
        rw [Finsupp.single_eq_of_ne (Ne.symm hd), Finsupp.single_eq_of_ne (Ne.symm hcd)]
    · simp only [hc, ↓reduceDIte, smul_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hcd : c ≠ coneLinkSimplex H d := fun heq ↦ hc (by rw [heq, coneLinkSimplex_last])
      rw [Finsupp.single_eq_of_ne (Ne.symm hcd)]

theorem projLinkChain_liftLinkChain {m r : ℕ} [DecidableEq (OppHyperplane F (m + 1))]
    (H H' : OppHyperplane F (m + 1)) (w : PosetChain (ProperSubspacePoset F m) r) :
    projLinkChain H r (liftLinkChain H' r w) = if H = H' then w else 0 := by
  classical
  ext d
  rw [projLinkChain_apply]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, ihx, ihy]
    split_ifs
    · rfl
    · simp
  | single d' a =>
    simp only [liftLinkChain, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    split_ifs with hHH
    · subst hHH
      by_cases hdd : d' = d
      · subst hdd
        simp
      · have hne : coneLinkSimplex H d' ≠ coneLinkSimplex H d := fun heq ↦ hdd
          (ChainSimplex.ext (funext fun k ↦ (lowerLinkOrderIso H).symm.injective (Subtype.ext (by
            have hk := congrArg (fun c ↦ c k.castSucc) heq
            simpa using hk))))
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hdd)]
    · have hne : coneLinkSimplex H' d' ≠ coneLinkSimplex H d := fun heq ↦ hHH (Subtype.ext (by
        have hlast := congrArg (fun c ↦ c (Fin.last (r + 1))) heq
        simpa using hlast.symm))
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

theorem castSucc_succAbove_last {m : ℕ} (j : Fin (m + 1)) :
    j.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
  have hnot : ¬ (Fin.last m).castSucc < j.castSucc :=
    not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
  simp [Fin.succAbove, hnot]

theorem projLinkChain_posetBoundary {m : ℕ} (hm : 1 ≤ m) (H : OppHyperplane F (m + 1)) (r : ℕ)
    (u : PosetChain (ProperSubspacePoset F (m + 1)) (r + 2)) :
    projLinkChain H r (posetBoundary (ProperSubspacePoset F (m + 1)) (r + 1) u) =
      posetBoundary (ProperSubspacePoset F m) r (projLinkChain H (r + 1) u) := by
  classical
  have hcomp : (projLinkChain H r).comp (posetBoundary (ProperSubspacePoset F (m + 1)) (r + 1)) =
      (posetBoundary (ProperSubspacePoset F m) r).comp (projLinkChain H (r + 1)) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [posetBoundary_single, Fin.sum_univ_castSucc, map_add, map_smul]
    have hlast0 : projLinkChain H r (Finsupp.single (c.face (Fin.last (r + 2))) 1) = 0 := by
      simp only [projLinkChain, Finsupp.linearCombination_single, one_smul, projLinkSimplex,
        dite_eq_right_iff]
      intro hlast_eq
      rw [ChainSimplex.face_apply, Fin.succAbove_last] at hlast_eq
      have hlt := c.strictMono' (Fin.castSucc_lt_last (Fin.last (r + 1)))
      rw [hlast_eq] at hlt
      exact absurd hlt (not_lt_of_oppHyperplane (by omega) H (c (Fin.last (r + 2))))
    rw [hlast0, smul_zero, add_zero, map_sum]
    by_cases hc : c (Fin.last (r + 2)) = H.1
    · simp only [projLinkChain, Finsupp.linearCombination_single, one_smul, projLinkSimplex, hc,
        ↓reduceDIte, posetBoundary_single, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjlast : (c.face j.castSucc) (Fin.last (r + 1)) = H.1 := by
        simp only [ChainSimplex.face_apply, castSucc_succAbove_last, hc]
      simp only [hjlast, ↓reduceDIte, Fin.val_castSucc]
      refine congrArg (fun d ↦ (-1 : ℤ) ^ (j : ℕ) • Finsupp.single d (1 : ℤ))
        (ChainSimplex.ext (funext fun k ↦ ?_))
      simp only [ChainSimplex.face_apply, truncLinkSimplex_apply]
      congr 1
      exact Subtype.ext (congrArg c.toFun Fin.castSucc_succAbove_castSucc)
    · simp only [projLinkChain, Finsupp.linearCombination_single, one_smul, projLinkSimplex, hc,
        ↓reduceDIte, map_zero, map_smul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjlast : (c.face j.castSucc) (Fin.last (r + 1)) ≠ H.1 := by
        simpa only [ChainSimplex.face_apply, castSucc_succAbove_last] using hc
      simp only [hjlast, ↓reduceDIte, smul_zero]
  exact LinearMap.congr_fun hcomp u

theorem posetBoundary_zero_apply_oppHyperplane {m : ℕ} (hm : 1 ≤ m) (H : OppHyperplane F (m + 1))
    (z : PosetChain (ProperSubspacePoset F (m + 1)) 1) :
    posetBoundary (ProperSubspacePoset F (m + 1)) 0 z
        ⟨fun _ ↦ H.1, fun _ _ h ↦ absurd h (by omega)⟩ =
      posetAugmentation (ProperSubspacePoset F m) (projLinkChain H 0 z) := by
  classical
  let vH : ChainSimplex (ProperSubspacePoset F (m + 1)) 0 :=
    ⟨fun _ ↦ H.1, fun _ _ h ↦ absurd h (by omega)⟩
  change posetBoundary (ProperSubspacePoset F (m + 1)) 0 z vH = _
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single c a =>
    rw [posetBoundary_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, projLinkChain,
      Finsupp.linearCombination_single, map_smul, projLinkSimplex]
    have h1ne : c.face 1 ≠ vH := fun heq ↦
      not_lt_of_oppHyperplane (by omega) H (c 1) (by
        have h0 : c 0 = H.1 := congrArg (fun d ↦ d 0) heq
        exact h0 ▸ c.strictMono' (Fin.zero_lt_one (n := 0)))
    rw [Finsupp.single_eq_of_ne (Ne.symm h1ne), neg_zero, add_zero]
    by_cases hc : c (Fin.last 1) = H.1
    · have h0eq : c.face 0 = vH := ChainSimplex.ext (funext fun k ↦ (Fin.eq_zero k) ▸ hc)
      simp only [h0eq, Finsupp.single_eq_same, hc, ↓reduceDIte, posetAugmentation_single,
        smul_eq_mul, mul_one]
    · have h0ne : c.face 0 ≠ vH := fun heq ↦ hc (congrArg (fun d ↦ d 0) heq)
      simp only [Finsupp.single_eq_of_ne (Ne.symm h0ne), hc, ↓reduceDIte, map_zero, smul_eq_mul,
        mul_zero]

theorem strictMono_nonOppVal (n : ℕ) :
    StrictMono (Subtype.val : NonOppSubposet F n → ProperSubspacePoset F n) :=
  fun _ _ h ↦ h

theorem injective_posetChainMap_nonOpp (n q : ℕ) :
    Function.Injective (posetChainMapStrictMono (strictMono_nonOppVal (F := F) n) q) := by
  intro x y hxy
  ext c
  have hval := DFunLike.congr_fun hxy (c.mapStrictMono (strictMono_nonOppVal n))
  have heval : ∀ z : PosetChain (NonOppSubposet F n) q,
      posetChainMapStrictMono (strictMono_nonOppVal n) q z
        (c.mapStrictMono (strictMono_nonOppVal n)) = z c := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv => simp [ihu, ihv]
    | single d a =>
      rw [posetChainMapStrictMono_single]
      by_cases hdc : d = c
      · subst hdc
        simp
      · have hne : d.mapStrictMono (strictMono_nonOppVal n) ≠
            c.mapStrictMono (strictMono_nonOppVal n) := fun h ↦
          hdc (ChainSimplex.ext (funext fun k ↦ Subtype.ext (congrArg (fun s ↦ s k) h)))
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hdc)]
  rwa [heval x, heval y] at hval

theorem exists_nonOpp_zero {n : ℕ} (z : PosetChain (ProperSubspacePoset F n) 0)
    (hz : ∀ H : OppHyperplane F n,
      z ⟨fun _ ↦ H.1, fun _ _ h ↦ absurd h (by omega)⟩ = 0) :
    ∃ z' : PosetChain (NonOppSubposet F n) 0,
      posetChainMapStrictMono (strictMono_nonOppVal n) 0 z' = z := by
  classical
  have hmem_non : ∀ c ∈ z.support, ¬ IsCompl (standardSubspace F n 1) (c 0).toSubmodule := by
    intro c hc hcompl
    have hceq : c = ⟨fun _ ↦ c 0, fun _ _ h ↦ absurd h (by omega)⟩ :=
      ChainSimplex.ext (funext fun k ↦ (Fin.eq_zero k) ▸ rfl)
    have h0 := hz ⟨c 0, hcompl⟩
    rw [← hceq] at h0
    exact Finsupp.mem_support_iff.mp hc h0
  let liftC : (c : {c // c ∈ z.support}) → ChainSimplex (NonOppSubposet F n) 0 :=
    fun c ↦ ⟨fun _ ↦ ⟨c.1 0, hmem_non c.1 c.2⟩, fun _ _ h ↦ absurd h (by omega)⟩
  let z' : PosetChain (NonOppSubposet F n) 0 :=
    ∑ c ∈ z.support.attach, Finsupp.single (liftC c) (z c.1)
  refine ⟨z', ?_⟩
  dsimp only [z']
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [posetChainMapStrictMono_single]
  congr 1
  exact ChainSimplex.ext (funext fun k ↦ (Fin.eq_zero k) ▸ rfl)

theorem exists_nonOpp_succ {m r : ℕ} (hm : 1 ≤ m)
    (z : PosetChain (ProperSubspacePoset F (m + 1)) (r + 1))
    (hz : ∀ H : OppHyperplane F (m + 1), projLinkChain H r z = 0) :
    ∃ z' : PosetChain (NonOppSubposet F (m + 1)) (r + 1),
      posetChainMapStrictMono (strictMono_nonOppVal (m + 1)) (r + 1) z' = z := by
  classical
  have hmem_non : ∀ c ∈ z.support, ∀ i : Fin (r + 2),
      ¬ IsCompl (standardSubspace F (m + 1) 1) (c i).toSubmodule := by
    intro c hc i hcompl
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · exact not_lt_of_oppHyperplane (by omega) ⟨c k.castSucc, hcompl⟩ (c (Fin.last (r + 1)))
        (c.strictMono' (Fin.castSucc_lt_last k))
    · let H : OppHyperplane F (m + 1) := ⟨c (Fin.last (r + 1)), hcompl⟩
      let d := truncLinkSimplex H c rfl
      have hcd : coneLinkSimplex H d = c := ChainSimplex.ext (funext fun k ↦ by
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [d]
        · exact coneLinkSimplex_last H d)
      have h0 : projLinkChain H r z d = 0 := by
        rw [hz H]
        rfl
      rw [projLinkChain_apply, hcd] at h0
      exact Finsupp.mem_support_iff.mp hc h0
  let liftC : (c : {c // c ∈ z.support}) → ChainSimplex (NonOppSubposet F (m + 1)) (r + 1) :=
    fun c ↦ ⟨fun i ↦ ⟨c.1 i, hmem_non c.1 c.2 i⟩, fun a b hab ↦ c.1.strictMono' hab⟩
  let z' : PosetChain (NonOppSubposet F (m + 1)) (r + 1) :=
    ∑ c ∈ z.support.attach, Finsupp.single (liftC c) (z c.1)
  refine ⟨z', ?_⟩
  dsimp only [z']
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [posetChainMapStrictMono_single]
  rfl

theorem coneLink_isOppositeToStandard {k : ℕ} (H : OppHyperplane F (k + 3))
    (C' : OppositeChamber F (k + 2)) :
    IsOppositeToStandard F (k + 3) ((completeFlagEquivChainSimplex (by omega)).symm
      (coneLinkSimplex H (completeFlagEquivChainSimplex (by omega) C'.1))) := by
  intro j
  rw [completeFlagEquivChainSimplex_symm_flag]
  change Disjoint (standardSubspace F (k + 3) (k + 2 - j.val))
    (coneLinkSimplex H (completeFlagEquivChainSimplex (by omega) C'.1)
      ⟨j.val, by omega⟩).toSubmodule
  rcases Fin.eq_castSucc_or_eq_last (⟨j.val, by omega⟩ : Fin (k + 2)) with ⟨i, hi⟩ | hlast
  · have hij : i.val = j.val := (congrArg Fin.val hi).symm
    rw [hi, coneLinkSimplex_castSucc, Submodule.disjoint_def]
    intro x hx_std hx_w
    let W := (lowerLinkOrderIso H).symm (completeFlagEquivChainSimplex (by omega) C'.1 i)
    have hpx_std : tailProj F (k + 2) x ∈ standardSubspace F (k + 2) (k + 1 - i.val) := by
      rw [mem_standardSubspace_iff_high_zero]
      intro r hr
      exact (mem_standardSubspace_iff_high_zero x).mp hx_std r.succ (by
        simp only [Fin.val_succ]
        omega)
    have hpx_flag : tailProj F (k + 2) x ∈ (C'.1.flag ⟨i.val, by omega⟩).toSubmodule := by
      have hy : tailProj F (k + 2) x ∈ (lowerLinkOrderIso H W).toSubmodule :=
        (mem_lowerLinkOrderIso_iff H W _).mpr ⟨x, hx_w, rfl⟩
      rwa [OrderIso.apply_symm_apply, completeFlagEquivChainSimplex_apply] at hy
    have hpx0 : tailProj F (k + 2) x = 0 :=
      Submodule.disjoint_def.mp (C'.2 ⟨i.val, by omega⟩) _ hpx_std hpx_flag
    have hx_u1 : x ∈ standardSubspace F (k + 3) 1 :=
      ker_tailProj (F := F) (k + 2) ▸ LinearMap.mem_ker.mpr hpx0
    have hle_H : W.1.toSubmodule ≤ H.1.toSubmodule := ProperSubspace.le_iff.mp W.2.le
    exact Submodule.disjoint_def.mp H.2.disjoint x hx_u1 (hle_H hx_w)
  · have hj_eq : j.val = k + 1 := by
      have hv := congrArg Fin.val hlast
      simp only [Fin.val_last] at hv
      omega
    have hstd_eq : standardSubspace F (k + 3) (k + 2 - j.val) = standardSubspace F (k + 3) 1 :=
      congrArg (standardSubspace F (k + 3)) (by omega)
    have hsub_eq : (coneLinkSimplex H (completeFlagEquivChainSimplex (by omega) C'.1)
        ⟨j.val, by omega⟩).toSubmodule = H.1.toSubmodule := by
      rw [hlast]
      exact congrArg ProperSubspace.toSubmodule (coneLinkSimplex_last H _)
    exact Submodule.disjoint_def.mpr fun x hx1 hx2 ↦
      Submodule.disjoint_def.mp H.2.disjoint x
        (Eq.mp (congrArg (x ∈ ·) hstd_eq) hx1) (Eq.mp (congrArg (x ∈ ·) hsub_eq) hx2)

theorem solomonTits_induction :
    ∀ k : ℕ,
      (∀ q : ℕ, q ≠ k → Subsingleton (ReducedPosetHomology (ProperSubspacePoset F (k + 2)) q)) ∧
      (∀ z ∈ posetCycles (ProperSubspacePoset F (k + 2)) k,
        (∀ C : OppositeChamber F (k + 2),
          z (completeFlagEquivChainSimplex (by omega) C.1) = 0) → z = 0) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun q hq ↦ Subsingleton.intro fun a b ↦ ?_, fun z hz hopp ↦ ?_⟩
    · rw [← sub_eq_zero]
      obtain ⟨⟨z, hz⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
      rw [← heq, ← ReducedPosetHomology.mk_eq_quotient_mk, ReducedPosetHomology.mk_eq_zero_iff]
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (Finsupp.ext fun c ↦ (isEmpty_chainSimplex_properSubspacePoset (F := F) (n := 2)
        (q := q) (by omega)).false c |>.elim).symm
    · rw [mem_posetCycles_zero] at hz
      have hsupp : ∀ c : ChainSimplex (ProperSubspacePoset F 2) 0,
          c ≠ ⟨fun _ ↦ stdLineProper (by omega), fun _ _ h ↦ absurd h (by omega)⟩ → z c = 0 := by
        intro c hc
        have hdisj : Disjoint (standardSubspace F 2 1) (c 0).toSubmodule := by
          rw [disjoint_iff]
          by_contra hinf
          have heq1 := eq_of_le_stdLine_of_ne_bot (by omega)
            (inf_le_left : standardSubspace F 2 1 ⊓ (c 0).toSubmodule ≤ _) hinf
          have hfr1 : Module.finrank F (c 0).toSubmodule = 1 := by
            have hlo := (c 0).one_le_subspaceRank
            have hhi : (c 0).subspaceRank < 2 := by
              simpa [Module.finrank_eq_card_basis (Pi.basisFun F (Fin 2))] using
                (c 0).subspaceRank_lt_finrank
            rw [ProperSubspace.subspaceRank_def, ← properSubspace_toSubmodule_eq] at hlo hhi
            omega
          have heq2 : standardSubspace F 2 1 ⊓ (c 0).toSubmodule = (c 0).toSubmodule :=
            Submodule.eq_of_le_of_finrank_eq inf_le_right (by
              rw [heq1, finrank_standardSubspace_eq (by omega), hfr1])
          exact hc (ChainSimplex.ext (funext fun i ↦ (Fin.eq_zero i) ▸ ProperSubspace.ext (by
            rw [← properSubspace_toSubmodule_eq, ← heq2, heq1]
            rfl)))
        let C : OppositeChamber F 2 :=
          ⟨(completeFlagEquivChainSimplex (by omega)).symm c, fun j ↦ by
            obtain rfl : j = ⟨0, by omega⟩ := Fin.ext (by omega)
            exact hdisj⟩
        have h0 := hopp C
        rwa [Equiv.apply_symm_apply] at h0
      let v₀ : ChainSimplex (ProperSubspacePoset F 2) 0 :=
        ⟨fun _ ↦ stdLineProper (by omega), fun _ _ h ↦ absurd h (by omega)⟩
      have hzeq : z = Finsupp.single v₀ (z v₀) := by
        ext c
        by_cases hcv : c = v₀
        · subst hcv
          simp
        · rw [hsupp c hcv, Finsupp.single_eq_of_ne hcv]
      rw [hzeq, posetAugmentation_single] at hz
      rw [hzeq, hz, Finsupp.single_zero]
  | succ k ih =>
    let m := k + 2
    have hm : 2 ≤ m := by omega
    change (∀ q : ℕ, q ≠ k + 1 →
        Subsingleton (ReducedPosetHomology (ProperSubspacePoset F (m + 1)) q)) ∧
      (∀ z ∈ posetCycles (ProperSubspacePoset F (m + 1)) (k + 1),
        (∀ C : OppositeChamber F (m + 1),
          z (completeFlagEquivChainSimplex (by omega) C.1) = 0) → z = 0)
    refine ⟨fun q hq ↦ Subsingleton.intro fun a b ↦ ?_, fun z hz hopp ↦ ?_⟩
    · rw [← sub_eq_zero]
      obtain ⟨⟨z, hz⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
      rw [← heq, ← ReducedPosetHomology.mk_eq_quotient_mk, ReducedPosetHomology.mk_eq_zero_iff]
      rcases q with _ | r
      · rw [mem_posetCycles_zero] at hz
        let suppH : Finset (OppHyperplane F (m + 1)) :=
          z.support.biUnion fun c ↦
            if hc : IsCompl (standardSubspace F (m + 1) 1) (c 0).toSubmodule
            then {⟨c 0, hc⟩} else ∅
        let d₀ : ChainSimplex (ProperSubspacePoset F m) 0 :=
          ⟨fun _ ↦ stdLineProper hm, fun _ _ h ↦ absurd h (by omega)⟩
        let Y₀ : PosetChain (ProperSubspacePoset F (m + 1)) 1 :=
          ∑ H ∈ suppH, z ⟨fun _ ↦ H.1, fun _ _ h ↦ absurd h (by omega)⟩ •
            liftLinkChain H 0 (Finsupp.single d₀ 1)
        let z₁ := z - posetBoundary (ProperSubspacePoset F (m + 1)) 0 Y₀
        have hz₁_van : ∀ H' : OppHyperplane F (m + 1),
            z₁ ⟨fun _ ↦ H'.1, fun _ _ h ↦ absurd h (by omega)⟩ = 0 := by
          intro H'
          simp only [z₁, Finsupp.coe_sub, Pi.sub_apply]
          rw [posetBoundary_zero_apply_oppHyperplane (by omega) H' Y₀]
          have hsum_eval : posetAugmentation (ProperSubspacePoset F m) (projLinkChain H' 0 Y₀) =
              if H' ∈ suppH then z ⟨fun _ ↦ H'.1, fun _ _ h ↦ absurd h (by omega)⟩ else 0 := by
            simp only [Y₀, map_sum, map_smul, projLinkChain_liftLinkChain]
            split_ifs with hmem
            · refine (Finset.sum_eq_single H' (fun H _ hne ↦ ?_)
                (fun h ↦ absurd hmem h)).trans ?_
              · have hne' : H' ≠ H := hne.symm
                simp only [hne', ↓reduceIte, map_zero, smul_zero]
              · simp only [↓reduceIte, posetAugmentation_single, smul_eq_mul, mul_one]
            · refine Finset.sum_eq_zero fun H hH ↦ ?_
              have hne : H' ≠ H := fun heq ↦ hmem (heq.symm ▸ hH)
              simp only [hne, ↓reduceIte, map_zero, smul_zero]
          rw [hsum_eval]
          split_ifs with hmem
          · exact sub_self _
          · have hz0 : z ⟨fun _ ↦ H'.1, fun _ _ h ↦ absurd h (by omega)⟩ = 0 := by
              by_contra hne
              apply hmem
              simp only [suppH, Finset.mem_biUnion, Finsupp.mem_support_iff]
              exact ⟨⟨fun _ ↦ H'.1, fun _ _ h ↦ absurd h (by omega)⟩, hne, by simp [H'.2]⟩
            rw [hz0, sub_zero]
        obtain ⟨z', hz'⟩ := exists_nonOpp_zero z₁ hz₁_van
        have hz'_cyc : z' ∈ posetCycles (NonOppSubposet F (m + 1)) 0 := by
          rw [mem_posetCycles_zero]
          have hc := LinearMap.congr_fun
            (posetAugmentation_comp_posetChainMapStrictMono (strictMono_nonOppVal (m + 1))) z'
          change posetAugmentation _ (posetChainMapStrictMono _ 0 z') =
            posetAugmentation _ z' at hc
          rw [← hc, hz']
          simp only [z₁, map_sub, hz, posetAugmentation_posetBoundary, sub_zero]
        have hzero : ReducedPosetHomology.mk z' hz'_cyc = 0 :=
          (subsingleton_reducedPosetHomology_nonOppSubposet (F := F) (n := m + 1) (by omega) 0).elim
            _ _
        obtain ⟨y', hy'⟩ := (ReducedPosetHomology.mk_eq_zero_iff hz'_cyc).mp hzero
        refine ⟨Y₀ + posetChainMapStrictMono (strictMono_nonOppVal (m + 1)) 1 y', ?_⟩
        have hbd := LinearMap.congr_fun
          (posetBoundary_comp_posetChainMapStrictMono (strictMono_nonOppVal (m + 1)) 0) y'
        change posetBoundary _ 0 (posetChainMapStrictMono _ 1 y') =
          posetChainMapStrictMono _ 0 (posetBoundary _ 0 y') at hbd
        rw [map_add, hbd, hy', hz']
        exact add_sub_cancel _ _
      · have hrk : r ≠ k := fun hr ↦ hq (by omega)
        have hproj_cyc : ∀ H : OppHyperplane F (m + 1),
            projLinkChain H r z ∈ posetCycles (ProperSubspacePoset F m) r := by
          intro H
          rcases r with _ | s
          · rw [mem_posetCycles_zero, ← posetBoundary_zero_apply_oppHyperplane (by omega) H z]
            rw [mem_posetCycles_succ] at hz
            rw [hz]
            rfl
          · rw [mem_posetCycles_succ, ← projLinkChain_posetBoundary (by omega) H s z]
            rw [mem_posetCycles_succ] at hz
            rw [hz, map_zero]
        have hex : ∀ H : OppHyperplane F (m + 1),
            ∃ yH : PosetChain (ProperSubspacePoset F m) (r + 1),
              posetBoundary (ProperSubspacePoset F m) r yH = projLinkChain H r z := by
          intro H
          have hsub := ih.1 r hrk
          exact (ReducedPosetHomology.mk_eq_zero_iff (hproj_cyc H)).mp (hsub.elim _ 0)
        let suppH : Finset (OppHyperplane F (m + 1)) :=
          z.support.biUnion fun c ↦
            if hc : IsCompl (standardSubspace F (m + 1) 1) (c (Fin.last (r + 1))).toSubmodule
            then {⟨c (Fin.last (r + 1)), hc⟩} else ∅
        let Y₁ : PosetChain (ProperSubspacePoset F (m + 1)) (r + 2) :=
          ∑ H ∈ suppH, liftLinkChain H (r + 1) (hex H).choose
        let z₁ := z - posetBoundary (ProperSubspacePoset F (m + 1)) (r + 1) Y₁
        have hz₁_van : ∀ H' : OppHyperplane F (m + 1), projLinkChain H' r z₁ = 0 := by
          intro H'
          simp only [z₁, map_sub]
          rw [projLinkChain_posetBoundary (by omega) H' r Y₁]
          have hsum_eval : projLinkChain H' (r + 1) Y₁ =
              if H' ∈ suppH then (hex H').choose else 0 := by
            simp only [Y₁, map_sum, projLinkChain_liftLinkChain]
            split_ifs with hmem
            · refine (Finset.sum_eq_single H' (fun H _ hne ↦ ?_)
                (fun h ↦ absurd hmem h)).trans (by simp only [↓reduceIte])
              have hne' : H' ≠ H := hne.symm
              simp only [hne', ↓reduceIte]
            · refine Finset.sum_eq_zero fun H hH ↦ ?_
              have hne : H' ≠ H := fun heq ↦ hmem (heq.symm ▸ hH)
              simp only [hne, ↓reduceIte]
          rw [hsum_eval]
          split_ifs with hmem
          · rw [(hex H').choose_spec, sub_self]
          · rw [map_zero, sub_zero]
            ext d
            rw [projLinkChain_apply, Finsupp.coe_zero, Pi.zero_apply]
            by_contra hne
            apply hmem
            simp only [suppH, Finset.mem_biUnion, Finsupp.mem_support_iff]
            exact ⟨coneLinkSimplex H' d, hne, by simp [H'.2]⟩
        obtain ⟨z', hz'⟩ := exists_nonOpp_succ (by omega) z₁ hz₁_van
        have hz'_cyc : z' ∈ posetCycles (NonOppSubposet F (m + 1)) (r + 1) := by
          rw [mem_posetCycles_succ]
          apply injective_posetChainMap_nonOpp (m + 1) r
          rw [map_zero, ← LinearMap.comp_apply, ← posetBoundary_comp_posetChainMapStrictMono,
            LinearMap.comp_apply, hz']
          rw [mem_posetCycles_succ] at hz
          simp only [z₁, map_sub, hz, posetBoundary_posetBoundary, sub_zero]
        have hzero : ReducedPosetHomology.mk z' hz'_cyc = 0 :=
          (subsingleton_reducedPosetHomology_nonOppSubposet (F := F) (n := m + 1) (by omega)
            (r + 1)).elim _ _
        obtain ⟨y', hy'⟩ := (ReducedPosetHomology.mk_eq_zero_iff hz'_cyc).mp hzero
        refine ⟨Y₁ + posetChainMapStrictMono (strictMono_nonOppVal (m + 1)) (r + 2) y', ?_⟩
        have hbd := LinearMap.congr_fun
          (posetBoundary_comp_posetChainMapStrictMono (strictMono_nonOppVal (m + 1)) (r + 1)) y'
        change posetBoundary _ (r + 1) (posetChainMapStrictMono _ (r + 2) y') =
          posetChainMapStrictMono _ (r + 1) (posetBoundary _ (r + 1) y') at hbd
        rw [map_add, hbd, hy', hz']
        exact add_sub_cancel _ _
    · have hproj_zero : ∀ H : OppHyperplane F (m + 1), projLinkChain H k z = 0 := by
        intro H
        have hcyc : projLinkChain H k z ∈ posetCycles (ProperSubspacePoset F m) k := by
          rcases k with _ | s
          · rw [mem_posetCycles_zero, ← posetBoundary_zero_apply_oppHyperplane (by omega) H z]
            rw [mem_posetCycles_succ] at hz
            rw [hz]
            rfl
          · rw [mem_posetCycles_succ, ← projLinkChain_posetBoundary (by omega) H s z]
            rw [mem_posetCycles_succ] at hz
            rw [hz, map_zero]
        refine ih.2 (projLinkChain H k z) hcyc fun C' ↦ ?_
        rw [projLinkChain_apply]
        let C : OppositeChamber F (m + 1) :=
          ⟨(completeFlagEquivChainSimplex (by omega)).symm
            (coneLinkSimplex H (completeFlagEquivChainSimplex hm C'.1)),
            coneLink_isOppositeToStandard H C'⟩
        have h0 := hopp C
        rwa [Equiv.apply_symm_apply] at h0
      obtain ⟨z', hz'⟩ := exists_nonOpp_succ (by omega) z hproj_zero
      have hz'_cyc : z' ∈ posetCycles (NonOppSubposet F (m + 1)) (k + 1) := by
        rw [mem_posetCycles_succ]
        apply injective_posetChainMap_nonOpp (m + 1) k
        rw [map_zero, ← LinearMap.comp_apply, ← posetBoundary_comp_posetChainMapStrictMono,
          LinearMap.comp_apply, hz']
        exact hz
      have hzero : ReducedPosetHomology.mk z' hz'_cyc = 0 :=
        (subsingleton_reducedPosetHomology_nonOppSubposet (F := F) (n := m + 1) (by omega)
          (k + 1)).elim _ _
      obtain ⟨y', hy'⟩ := (ReducedPosetHomology.mk_eq_zero_iff hz'_cyc).mp hzero
      have hy'0 : y' = 0 := Finsupp.ext fun d ↦
        (isEmpty_chainSimplex_properSubspacePoset (F := F) (n := m + 1) (q := k + 2)
          (by omega)).false (d.mapStrictMono (strictMono_nonOppVal (m + 1))) |>.elim
      rw [hy'0, map_zero] at hy'
      rw [← hz', ← hy', map_zero]

/-- Homological Solomon–Tits vanishing: for every `n ≥ 2` and `q ≠ n - 2`,
`ReducedPosetHomology (ProperSubspacePoset F n) q` is `Subsingleton`
(`\label{thm:stb-solomon-tits-steinberg-basis}`). -/
theorem subsingleton_reducedPosetHomology_properSubspacePoset {n : ℕ} (hn : 2 ≤ n) {q : ℕ}
    (hq : q ≠ n - 2) :
    Subsingleton (ReducedPosetHomology (ProperSubspacePoset F n) q) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (solomonTits_induction (F := F) k).1 q hq

/-- Free `ℤ`-basis of `SteinbergModuleStd F n` (`n ≥ 2`) indexed by `OppositeChamber F n`,
sending `C` to `apartmentClass hn (oppositeAdaptedBasis hn C)`
(`\label{thm:stb-solomon-tits-steinberg-basis}`). -/
noncomputable def oppositeChamberBasis {n : ℕ} (hn : 2 ≤ n) :
    Module.Basis (OppositeChamber F n) ℤ (SteinbergModuleStd F n) :=
  let L : (OppositeChamber F n →₀ ℤ) →ₗ[ℤ] SteinbergModuleStd F n :=
    Finsupp.linearCombination ℤ fun C ↦ apartmentClass hn (oppositeAdaptedBasis hn C)
  have hRL : (oppositeChamberCoord hn).comp L = LinearMap.id := by
    refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
    simp [L, oppositeChamberCoord_apartmentClass]
  have hinj : Function.Injective (oppositeChamberCoord (F := F) hn) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let z := steinbergStdCycleEquiv hn x
    have hz0 : z.1 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      refine (solomonTits_induction (F := F) k).2 z.1 z.2 fun C ↦ ?_
      have hcoord : oppositeChamberCoord hn x C = 0 := by
        rw [hx]
        rfl
      simpa [oppositeChamberCoord, z, oppositeChamberChainCoord_apply] using hcoord
    exact (steinbergStdCycleEquiv hn).injective (by
      rw [map_zero]
      exact Subtype.ext hz0)
  Module.Basis.ofRepr (LinearEquiv.ofLinearMap (oppositeChamberCoord hn) L hRL
    (LinearMap.ext fun x ↦ hinj (LinearMap.congr_fun hRL (oppositeChamberCoord hn x))))

@[simp]
theorem oppositeChamberBasis_apply {n : ℕ} (hn : 2 ≤ n) (C : OppositeChamber F n) :
    oppositeChamberBasis hn C = apartmentClass hn (oppositeAdaptedBasis hn C) := by
  rw [oppositeChamberBasis, Module.Basis.coe_ofRepr]
  change (Finsupp.linearCombination ℤ fun C ↦ apartmentClass hn (oppositeAdaptedBasis hn C))
    (Finsupp.single C 1) = _
  rw [Finsupp.linearCombination_single]
  exact @one_smul ℤ _ _ (SteinbergModule.instModuleInt n).toMulAction _

end SolomonTits

/-- `SteinbergModuleStd F n` is a free `ℤ`-module for every division ring `F` and `n : ℕ`
(`\label{thm:stb-solomon-tits-steinberg-basis}`). -/
noncomputable instance instModuleFreeSteinbergModuleStd (F : Type u) [DivisionRing F] :
    (n : ℕ) → Module.Free ℤ (SteinbergModule F (Fin n → F) n)
  | 0 =>
    have hsub0 : Subsingleton (ReducedPosetHomology (ProperSubspacePoset F 0) 0) :=
      Subsingleton.intro fun a b ↦ by
        obtain ⟨⟨za, hza⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨⟨zb, hzb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        congr 1
        refine Subtype.ext (Finsupp.ext fun c ↦ ?_)
        exact (isEmpty_chainSimplex_properSubspacePoset (F := F) (n := 0) (q := 0)
          (by omega)).false c |>.elim
    have hsub : Subsingleton (SteinbergModuleStd F 0) :=
      (SteinbergModule.equivZero (F := F) (V := Fin 0 → F)).injective.subsingleton
    @Module.Free.of_subsingleton ℤ (SteinbergModuleStd F 0) _ _ _ hsub
  | 1 => Module.Free.of_equiv (SteinbergModule.equivULiftOne (F := F) (V := Fin 1 → F)).symm
  | d + 2 => Module.Free.of_basis (oppositeChamberBasis (F := F) (n := d + 2) (by omega))

/-! ### 3. Concrete non-vacuity witnesses in `ℚ^2`, `ℚ^3` and single-chamber sharpness -/

/-- Order-reversing involution `i ↦ n - 1 - i` of `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by
    dsimp only
    omega)
  right_inv i := Fin.ext (by
    dsimp only
    omega)

theorem stdApartmentClass_ne_zero {F : Type u} [DivisionRing F] {n : ℕ} (hn : 2 ≤ n) :
    apartmentClass hn (Pi.basisFun F (Fin n)) ≠ 0 := by
  let bRev := (Pi.basisFun F (Fin n)).reindex (revPerm n)
  have hbRev : ∀ r : Fin n, bRev r = Pi.single (⟨n - 1 - r.val, by omega⟩ : Fin n) (1 : F) := by
    intro r
    simp [bRev, revPerm, Pi.basisFun_apply]
  let cRev := basisFlagSimplex hn bRev 1
  have hopp : IsOppositeToStandard F n ((completeFlagEquivChainSimplex hn).symm cRev) := by
    intro j
    rw [completeFlagEquivChainSimplex_symm_flag, Submodule.disjoint_def]
    intro x hx_std hx_flag
    rw [basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span] at hx_flag
    have hx_high : ∀ i : Fin n, i.val < n - 1 - j.val → x i = 0 := by
      clear hx_std
      induction hx_flag using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨r, hr, rfl⟩
        rw [Finset.mem_coe, mem_prefixFinset_iff] at hr
        rcases hr with ⟨a, ha, rfl⟩
        rw [Equiv.Perm.one_apply, hbRev a]
        intro i hi
        refine Pi.single_eq_of_ne (Fin.ne_of_val_ne ?_) 1
        dsimp only at ha ⊢
        omega
      | zero => exact fun _ _ ↦ rfl
      | add _ _ _ _ ih1 ih2 => exact fun i hi ↦ by simp [ih1 i hi, ih2 i hi]
      | smul _ _ _ ih => exact fun i hi ↦ by simp [ih i hi]
    ext i
    by_cases hi : n - 1 - j.val ≤ i.val
    · exact (mem_standardSubspace_iff_high_zero x).mp hx_std i hi
    · exact hx_high i (not_le.mp hi)
  let CRev : OppositeChamber F n := ⟨(completeFlagEquivChainSimplex hn).symm cRev, hopp⟩
  have hadapt : oppositeAdaptedBasis hn CRev = bRev := by
    ext r i
    rw [oppositeAdaptedBasis_apply, hbRev r]
    by_cases hr : r.val < n - 1
    · dsimp only [oppositeAdaptedVec]
      simp only [hr, ↓reduceDIte]
      let hmem := opposite_single_mem_sup hn CRev hr
      let u := (Submodule.mem_sup.mp hmem).choose
      let v := (Submodule.mem_sup.mp hmem).choose_spec.2.choose
      have hu : u ∈ standardSubspace F n (n - 1 - r.val) :=
        (Submodule.mem_sup.mp hmem).choose_spec.1
      have hv : v ∈ (CRev.1.flag ⟨r.val, hr⟩).toSubmodule :=
        (Submodule.mem_sup.mp hmem).choose_spec.2.choose_spec.1
      have huv : u + v = Pi.single (⟨n - 1 - r.val, by omega⟩ : Fin n) (1 : F) :=
        (Submodule.mem_sup.mp hmem).choose_spec.2.choose_spec.2
      have he_mem : Pi.single (⟨n - 1 - r.val, by omega⟩ : Fin n) (1 : F) ∈
          (CRev.1.flag ⟨r.val, hr⟩).toSubmodule := by
        dsimp only [CRev]
        rw [completeFlagEquivChainSimplex_symm_flag]
        dsimp only [cRev]
        rw [basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span, ← hbRev r]
        refine Submodule.subset_span ⟨r, ?_, rfl⟩
        rw [Finset.mem_coe, mem_prefixFinset_iff]
        exact ⟨r, le_refl _, rfl⟩
      have hu0 : u = 0 :=
        Submodule.disjoint_def.mp (hopp ⟨r.val, hr⟩) _ hu (by
          have heq : u = Pi.single (⟨n - 1 - r.val, by omega⟩ : Fin n) (1 : F) - v :=
            eq_sub_of_add_eq huv
          rw [heq]
          exact sub_mem he_mem hv)
      rw [hu0, zero_add] at huv
      exact congrFun huv i
    · have hr_eq : n - 1 - r.val = 0 := by omega
      dsimp only [oppositeAdaptedVec]
      simp only [hr, ↓reduceDIte]
      have hidx : (⟨0, by omega⟩ : Fin n) = ⟨n - 1 - r.val, by omega⟩ := Fin.ext hr_eq.symm
      rw [hidx]
  have hbasis_ne : apartmentClass hn bRev ≠ 0 := by
    rw [← hadapt, ← oppositeChamberBasis_apply]
    exact (oppositeChamberBasis hn).linearIndependent.ne_zero CRev
  intro hzero
  apply hbasis_ne
  rw [show bRev = (Pi.basisFun F (Fin n)).reindex (revPerm n) from rfl,
    apartmentClass_reindex, hzero]
  exact zsmul_zero (Equiv.Perm.sign (revPerm n) : ℤ)

/-- Concrete witness in `ℚ^2`: the standard apartment class in `SteinbergModuleStd ℚ 2` is nonzero
(`\label{prop:stb-steinberg-witnesses-sharpness}`). -/
theorem ratStdApartmentClass2_ne_zero :
    apartmentClass (by decide : 2 ≤ 2) (Pi.basisFun ℚ (Fin 2)) ≠ 0 :=
  stdApartmentClass_ne_zero (by decide)

/-- Concrete witness in `ℚ^3`: the standard apartment class in `SteinbergModuleStd ℚ 3` is nonzero
(`\label{prop:stb-steinberg-witnesses-sharpness}`). -/
theorem ratStdApartmentClass3_ne_zero :
    apartmentClass (by decide : 2 ≤ 3) (Pi.basisFun ℚ (Fin 3)) ≠ 0 :=
  stdApartmentClass_ne_zero (by decide)

/-- Sharpness of Weyl alternation: a single `(n - 2)`-simplex `[c]` is NEVER a reduced cycle
(`\label{prop:stb-steinberg-witnesses-sharpness}`). -/
theorem single_chamber_not_mem_posetCycles {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 2 ≤ n)
    (c : ChainSimplex (ProperSubspace F V) (n - 2)) :
    Finsupp.single c (1 : ℤ) ∉ posetCycles (ProperSubspace F V) (n - 2) := by
  match n, hn with
  | 2, _ =>
    change posetAugmentation (ProperSubspace F V) (Finsupp.single c 1) ≠ 0
    rw [posetAugmentation_single]
    exact one_ne_zero
  | d + 3, _ =>
    change posetBoundary (ProperSubspace F V) d (Finsupp.single c 1) ≠ 0
    intro hbd
    have hval : posetBoundary (ProperSubspace F V) d (Finsupp.single c 1) (c.face 0) = 0 := by
      rw [hbd]
      rfl
    rw [posetBoundary_single, finsupp_sum_apply, Finset.sum_eq_single 0] at hval
    · simp at hval
    · intro j _ hj0
      simp [Finsupp.single_eq_of_ne (c.face_injective.ne hj0.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Standard coordinate chamber `[ℚ e_0 < ℚ e_0 ⊕ ℚ e_1]` in `ProperSubspacePoset ℚ 3`. -/
noncomputable def ratStdChamberSimplex3 : ChainSimplex (ProperSubspacePoset ℚ 3) 1 :=
  basisFlagSimplex (by decide : 2 ≤ 3) (Pi.basisFun ℚ (Fin 3)) 1

/-- Concrete sharpness counterexample in `ℚ^3`: `∂_0 [ratStdChamberSimplex3] ≠ 0`
(`\label{prop:stb-steinberg-witnesses-sharpness}`). -/
theorem posetBoundary_single_ratStdChamberSimplex3_ne_zero :
    posetBoundary (ProperSubspacePoset ℚ 3) 0 (Finsupp.single ratStdChamberSimplex3 1) ≠ 0 :=
  single_chamber_not_mem_posetCycles (n := 3) (by decide) ratStdChamberSimplex3

end NumberTheory.KTheory.SolomonTitsBuilding
