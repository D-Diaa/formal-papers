module

public import PaperLib.Combinatorics.BooleanFunction.MultilinearDegree

/-!
# Gotsman--Linial Equivalence and Sensitivity versus Polynomial Degree

This module (`PaperLib.Combinatorics.BooleanFunction.GotsmanLinial`) develops the complementary
induced maximum degree $\Gamma(S) = \max\{\Delta(Q^n[S]), \Delta(Q^n[S^c])\}$, the Gotsman--Linial
equivalence between induced hypercube maximum-degree lower bounds and Boolean
sensitivity-versus-degree bounds, and Hao Huang's sensitivity--degree theorem
$\sqrt{\deg(f)} \le s(f)$ ($\deg(f) \le s(f)^2$). All results are proved under standard Lean axioms
inside `namespace PaperLib`.

## Main declarations

- `PaperLib.SimpleGraph.partitionMaxDegree`:
  $\Gamma(S) = \max\{\Delta(Q^n[S]), \Delta(Q^n[S^c])\}$.
- `PaperLib.SimpleGraph.untwistFun`, `PaperLib.SimpleGraph.partitionMaxDegree_parityTwistedSet`,
  `PaperLib.SimpleGraph.booleanSensitivity_untwistFun`: correspondence $\Gamma(S_f) = s(f)$ between
  subsets of $Q^n$ and Boolean functions on $\mathrm{Fin}\,n \to \mathrm{Bool}$.
- `PaperLib.SimpleGraph.gotsman_linial_iff`, `PaperLib.SimpleGraph.gotsman_linial_pos_iff`:
  full-domain and positive-dimension nonconstant forms of the Gotsman--Linial equivalence.
- `PaperLib.BooleanFunction.sqrt_realDegree_le_booleanSensitivity`,
  `PaperLib.BooleanFunction.sqrt_realDegree_le_booleanSensitivity_fin`,
  `PaperLib.BooleanFunction.realDegree_le_booleanSensitivity_sq`: Huang's sensitivity--degree
  bounds $\sqrt{\deg(f)} \le s(f)$ and $\deg(f) \le s(f)^2$.
-/

public section

section SimpleGraphSection

open _root_.SimpleGraph

namespace PaperLib

namespace SimpleGraph

/-- Maximum degree invariant $\Gamma(S) := \max\{\Delta(Q^n[S]), \Delta(Q^n[S^c])\}$ of an induced
vertex subset $S \subseteq \{0, 1\}^n$ and its complement. -/
def partitionMaxDegree {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  max ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree
    ((hypercubeGraph n).induce ((Sᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool))).maxDegree

lemma partitionMaxDegree_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    partitionMaxDegree S =
      max ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree
        ((hypercubeGraph n).induce
          ((Sᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool))).maxDegree := by
  rfl

/-- Inverse Gotsman--Linial parity-untwisting map sending $S \subseteq \{0, 1\}^n$ to the Boolean
function $f_S(x) := (x \in S) \oplus \mathrm{parity}(x)$. -/
def untwistFun {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) : Bool :=
  decide (x ∈ S) != _root_.BooleanFunction.parity x

lemma untwistFun_def {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    untwistFun S x = (decide (x ∈ S) != _root_.BooleanFunction.parity x) := by
  rfl

@[simp, grind =]
lemma parityTwistedSet_untwistFun {n : ℕ} (S : Finset (Fin n → Bool)) :
    parityTwistedSet (untwistFun S) = S := by
  ext x
  simp only [mem_parityTwistedSet_iff, untwistFun_def]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Exact Gotsman--Linial degree-sensitivity identity: for every $n : \mathbb{N}$ and every
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$, $\Gamma(S_f) = s(f)$. -/
@[simp, grind =]
theorem partitionMaxDegree_parityTwistedSet {n : ℕ} (f : (Fin n → Bool) → Bool) :
    partitionMaxDegree (parityTwistedSet f) = _root_.BooleanFunction.booleanSensitivity f := by
  have hsens_not : _root_.BooleanFunction.booleanSensitivity (fun x ↦ !f x) =
      _root_.BooleanFunction.booleanSensitivity f := by
    have hpt : ∀ x, _root_.BooleanFunction.pointwiseSensitivity (fun y ↦ !f y) x =
        _root_.BooleanFunction.pointwiseSensitivity f x := fun x ↦ by
      rw [_root_.BooleanFunction.pointwiseSensitivity_def,
        _root_.BooleanFunction.pointwiseSensitivity_def]
      congr 1; ext i
      simp only [_root_.BooleanFunction.mem_sensitiveCoords_iff]
      cases f x <;> cases f (_root_.BooleanFunction.flipCoord i x) <;> decide
    rw [_root_.BooleanFunction.booleanSensitivity_def,
      _root_.BooleanFunction.booleanSensitivity_def, funext hpt]
  refine le_antisymm ?_ ?_
  · rw [partitionMaxDegree_def, ← parityTwistedSet_not]
    exact max_le (maxDegree_induce_parityTwistedSet_le f)
      ((maxDegree_induce_parityTwistedSet_le (fun x ↦ !f x)).trans_eq hsens_not)
  · obtain ⟨x₀, hx₀⟩ :=
      _root_.BooleanFunction.exists_pointwiseSensitivity_eq_booleanSensitivity f
    rw [← hx₀, partitionMaxDegree_def]
    by_cases hmem : x₀ ∈ parityTwistedSet f
    · let u : (parityTwistedSet f : Set (Fin n → Bool)) := ⟨x₀, hmem⟩
      calc
        _root_.BooleanFunction.pointwiseSensitivity f x₀ =
            ((hypercubeGraph n).induce (parityTwistedSet f : Set (Fin n → Bool))).degree u :=
          (degree_induce_parityTwistedSet f u).symm
        _ ≤ ((hypercubeGraph n).induce
              (parityTwistedSet f : Set (Fin n → Bool))).maxDegree :=
          degree_le_maxDegree _ u
        _ ≤ _ := le_max_left _ _
    · let u : (((parityTwistedSet f)ᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) :=
        ⟨x₀, Finset.mem_compl.mpr hmem⟩
      calc
        _root_.BooleanFunction.pointwiseSensitivity f x₀ =
            ((hypercubeGraph n).induce
              (((parityTwistedSet f)ᶜ : Finset (Fin n → Bool)) :
                Set (Fin n → Bool))).degree u :=
          (degree_induce_compl_parityTwistedSet f u).symm
        _ ≤ ((hypercubeGraph n).induce
              (((parityTwistedSet f)ᶜ : Finset (Fin n → Bool)) :
                Set (Fin n → Bool))).maxDegree :=
          degree_le_maxDegree _ u
        _ ≤ _ := le_max_right _ _

/-- For every subset $S \subseteq \{0, 1\}^n$, the sensitivity of
`PaperLib.SimpleGraph.untwistFun S` equals `PaperLib.SimpleGraph.partitionMaxDegree S`. -/
@[simp, grind =]
theorem booleanSensitivity_untwistFun {n : ℕ} (S : Finset (Fin n → Bool)) :
    _root_.BooleanFunction.booleanSensitivity (untwistFun S) = partitionMaxDegree S := by
  rw [← partitionMaxDegree_parityTwistedSet (untwistFun S), parityTwistedSet_untwistFun]

private lemma exists_subfunction_full_degree {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hpos : 1 ≤ BooleanFunction.realDegree f) :
    ∃ f' : (Fin (BooleanFunction.realDegree f) → Bool) → Bool,
      BooleanFunction.realDegree f' = BooleanFunction.realDegree f ∧
      _root_.BooleanFunction.booleanSensitivity f' ≤
        _root_.BooleanFunction.booleanSensitivity f := by
  set d := BooleanFunction.realDegree f
  have hnot_le : ¬ BooleanFunction.realDegree f ≤ d - 1 := by omega
  rw [BooleanFunction.realDegree_fin_le_iff_hasDegreeLE] at hnot_le
  simp only [CommunicationComplexity.hasDegreeLE_iff, not_forall] at hnot_le
  obtain ⟨T, hT_not⟩ := hnot_le
  push Not at hT_not
  obtain ⟨hT_gt, hT_walsh⟩ := hT_not
  have hT_le : T.card ≤ d := by
    by_contra! hlt
    have hdeg_d := (BooleanFunction.realDegree_fin_le_iff_hasDegreeLE f).mp le_rfl T hlt
    exact hT_walsh hdeg_d
  have hT_card : T.card = d := by omega
  let eT : Fin d ≃ T := (Fintype.equivOfCardEq (by simp [hT_card])).symm
  let merge (u : Fin d → Bool) (v : {j : Fin m // j ∉ T} → Bool) : Fin m → Bool := fun j ↦
    if hj : j ∈ T then u (eT.symm ⟨j, hj⟩) else v ⟨j, hj⟩
  let mergeEquiv : ((Fin d → Bool) × ({j : Fin m // j ∉ T} → Bool)) ≃ (Fin m → Bool) :=
    { toFun := fun p ↦ merge p.1 p.2
      invFun := fun z ↦ (fun r ↦ z (eT r).val, fun j ↦ z j.val)
      left_inv := fun ⟨u, v⟩ ↦ by
        ext r
        · simp [merge, (eT r).prop]
        · simp [merge, r.prop]
      right_inv := fun z ↦ by
        ext j
        by_cases hj : j ∈ T <;> simp [merge, hj] }
  have hwalsh_merge : ∀ (u : Fin d → Bool) (v : {j : Fin m // j ∉ T} → Bool),
      CommunicationComplexity.walshChar T (merge u v) =
        CommunicationComplexity.walshChar Finset.univ u := fun u v ↦ by
    rw [CommunicationComplexity.walshChar_eq_prod_boolSign,
      CommunicationComplexity.walshChar_eq_prod_boolSign, ← T.prod_coe_sort, ← eT.prod_comp]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [merge, (eT r).prop]
  have hsum_ne : (∑ v : {j : Fin m // j ∉ T} → Bool,
      ∑ u : Fin d → Bool, (f (merge u v)).toReal *
        CommunicationComplexity.walshChar Finset.univ u) ≠ 0 := by
    intro h0
    apply hT_walsh
    rw [CommunicationComplexity.walshCoeff_def, ← Equiv.sum_comp mergeEquiv, Fintype.sum_prod_type,
      Finset.sum_comm]
    simpa only [mergeEquiv, Equiv.coe_fn_mk, hwalsh_merge] using h0
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  let f' : (Fin d → Bool) → Bool := fun u ↦ f (merge u v₀)
  refine ⟨f', ?_, ?_⟩
  · have hle : BooleanFunction.realDegree f' ≤ d :=
      (BooleanFunction.realDegree_le_card f').trans_eq (Fintype.card_fin d)
    by_contra hne
    have hle' : BooleanFunction.realDegree f' ≤ d - 1 := by omega
    have hdeg' := (BooleanFunction.realDegree_fin_le_iff_hasDegreeLE f').mp hle'
      Finset.univ (by rw [Finset.card_fin]; omega)
    exact hv₀ (by simpa only [CommunicationComplexity.walshCoeff_def, f'] using hdeg')
  · rw [_root_.BooleanFunction.booleanSensitivity_def]
    refine Finset.sup_le fun u _ ↦ ?_
    have hpt_le : _root_.BooleanFunction.pointwiseSensitivity f' u ≤
        _root_.BooleanFunction.pointwiseSensitivity f (merge u v₀) := by
      rw [_root_.BooleanFunction.pointwiseSensitivity_def,
        _root_.BooleanFunction.pointwiseSensitivity_def]
      refine Finset.card_le_card_of_injOn (fun r ↦ (eT r).val) (fun r hr ↦ ?_)
        (fun r₁ _ r₂ _ h ↦ eT.injective (Subtype.ext h))
      simp only [Finset.mem_coe, _root_.BooleanFunction.mem_sensitiveCoords_iff] at hr ⊢
      have hflip : merge (_root_.BooleanFunction.flipCoord r u) v₀ =
          _root_.BooleanFunction.flipCoord (eT r).val (merge u v₀) := by
        ext j
        by_cases hj : j = (eT r).val
        · subst hj
          simp [merge, (eT r).prop]
        · by_cases hjT : j ∈ T
          · have hne_r : eT.symm ⟨j, hjT⟩ ≠ r := fun heq ↦
              hj (congrArg Subtype.val (eT.apply_symm_apply ⟨j, hjT⟩ ▸ congrArg eT heq))
            simp [merge, hjT, _root_.BooleanFunction.flipCoord_of_ne _ hne_r,
              _root_.BooleanFunction.flipCoord_of_ne _ hj]
          · simp [merge, hjT, _root_.BooleanFunction.flipCoord_of_ne _ hj]
      rwa [← hflip]
    exact hpt_le.trans
      (_root_.BooleanFunction.pointwiseSensitivity_le_booleanSensitivity f (merge u v₀))

/-- **Gotsman--Linial Equivalence (Positive-Dimension Nonconstant Form)**: for any function
$h : \mathbb{N} \to \mathbb{R}$, lower bounding $\Gamma(H) \ge h(n)$ across all $n \ge 1$ and all
induced subgraphs $H$ of $Q^n$ with $|V(H)| \ne 2^{n-1}$ is equivalent to lower bounding
$s(f) \ge h(\deg(f))$ across all nonconstant Boolean functions $f$ ($\deg(f) \ne 0$). -/
theorem gotsman_linial_pos_iff (h : ℕ → ℝ) :
    (∀ (n : ℕ), 1 ≤ n → ∀ S : Finset (Fin n → Bool),
      S.card ≠ 2 ^ (n - 1) → h n ≤ (partitionMaxDegree S : ℝ)) ↔
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      BooleanFunction.realDegree f ≠ 0 →
        h (BooleanFunction.realDegree f) ≤
          (_root_.BooleanFunction.booleanSensitivity f : ℝ)) := by
  refine ⟨fun ha n f hf_ne ↦ ?_, fun hb n hn S hS ↦ ?_⟩
  · have hpos : 1 ≤ BooleanFunction.realDegree f := Nat.one_le_iff_ne_zero.mpr hf_ne
    obtain ⟨f', hdeg', hsens'⟩ := exists_subfunction_full_degree hpos
    have hcard_ne : (parityTwistedSet f').card ≠ 2 ^ (BooleanFunction.realDegree f - 1) :=
      (BooleanFunction.realDegree_eq_iff_card_parityTwistedSet_ne hpos f').mp hdeg'
    have hbound := ha (BooleanFunction.realDegree f) hpos (parityTwistedSet f') hcard_ne
    rw [partitionMaxDegree_parityTwistedSet] at hbound
    exact hbound.trans (Nat.cast_le.mpr hsens')
  · let f := untwistFun S
    have hdeg_eq : BooleanFunction.realDegree f = n :=
      (BooleanFunction.realDegree_eq_iff_card_parityTwistedSet_ne hn f).mpr
        (by rwa [parityTwistedSet_untwistFun])
    have hdeg_ne : BooleanFunction.realDegree f ≠ 0 := by omega
    have hbound := hb n f hdeg_ne
    rwa [hdeg_eq, booleanSensitivity_untwistFun] at hbound

/-- **Gotsman--Linial Equivalence (Full-Domain Form)**: for any function $h : \mathbb{N} \to
\mathbb{R}$, lower bounding $\Gamma(H) \ge h(n)$ across all $n : \mathbb{N}$ and all induced
subgraphs $H$ of $Q^n$ with $|V(H)| \ne 2^{n-1}$ (in $\mathbb{R}$) is equivalent to lower bounding
$s(f) \ge h(\deg(f))$ across all Boolean functions $f$. -/
theorem gotsman_linial_iff (h : ℕ → ℝ) :
    (∀ (n : ℕ) (S : Finset (Fin n → Bool)),
      (S.card : ℝ) ≠ (2 : ℝ) ^ ((n : ℤ) - 1) → h n ≤ (partitionMaxDegree S : ℝ)) ↔
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      h (BooleanFunction.realDegree f) ≤
        (_root_.BooleanFunction.booleanSensitivity f : ℝ)) := by
  refine ⟨fun ha n f ↦ ?_, fun hb n S hS ↦ ?_⟩
  · by_cases hf0 : BooleanFunction.realDegree f = 0
    · rw [hf0]
      have h0 : ((∅ : Finset (Fin 0 → Bool)).card : ℝ) ≠ (2 : ℝ) ^ ((0 : ℤ) - 1) := by norm_num
      have hbound0 := ha 0 ∅ h0
      have hpart0 : partitionMaxDegree (∅ : Finset (Fin 0 → Bool)) = 0 := by
        rw [partitionMaxDegree_def]
        have h1 : ((hypercubeGraph 0).induce
            ((∅ : Finset (Fin 0 → Bool)) : Set (Fin 0 → Bool))).maxDegree = 0 :=
          maxDegree_of_subsingleton _
        have h2 : ((hypercubeGraph 0).induce
            (((∅ : Finset (Fin 0 → Bool))ᶜ : Finset (Fin 0 → Bool)) :
              Set (Fin 0 → Bool))).maxDegree = 0 := maxDegree_of_subsingleton _
        rw [h1, h2, max_self]
      rw [hpart0, Nat.cast_zero] at hbound0
      exact hbound0.trans (Nat.cast_nonneg _)
    · refine (gotsman_linial_pos_iff h).mp (fun m hm T hT ↦ ha m T ?_) n f hf0
      have hpow : (2 : ℝ) ^ ((m : ℤ) - 1) = ((2 ^ (m - 1) : ℕ) : ℝ) := by
        have hm_eq : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hm_eq, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]
      exact fun heq ↦ hT (Nat.cast_injective heq)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := hb 0 (fun _ ↦ false)
      rw [BooleanFunction.realDegree_const, _root_.BooleanFunction.booleanSensitivity_const,
        Nat.cast_zero] at h0
      exact h0.trans (Nat.cast_nonneg _)
    · have hpow : (2 : ℝ) ^ ((n : ℤ) - 1) = ((2 ^ (n - 1) : ℕ) : ℝ) := by
        have hn_eq : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
        rw [hn_eq, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hS_nat : S.card ≠ 2 ^ (n - 1) := fun heq ↦ hS (by rw [hpow, heq])
      exact (gotsman_linial_pos_iff h).mpr (fun m f _ ↦ hb m f) n hn S hS_nat

/-- For every $n \ge 1$ and every subset $S \subseteq \{0, 1\}^n$ with $|S| \ne 2^{n-1}$,
$\sqrt{n} \le \Gamma(S)$. -/
theorem sqrt_le_partitionMaxDegree_of_card_ne {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) (hS : S.card ≠ 2 ^ (n - 1)) :
    Real.sqrt n ≤ (partitionMaxDegree S : ℝ) := by
  have hsum : S.card + Sᶜ.card = 2 * 2 ^ (n - 1) := by
    rw [Finset.card_compl, Fintype.card_congr (Equiv.refl _),
      _root_.BooleanFunction.card_boolCube]
    have hle := (Finset.card_le_univ S).trans_eq (_root_.BooleanFunction.card_boolCube n)
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    omega
  rw [partitionMaxDegree_def, Nat.cast_max]
  rcases lt_or_gt_of_ne hS with hlt | hgt
  · have hc_gt : 2 ^ (n - 1) < Sᶜ.card := by omega
    exact (sqrt_le_maxDegree_induce_hypercubeGraph_finset_of_card_gt hn Sᶜ hc_gt).trans
      (le_max_right _ _)
  · exact (sqrt_le_maxDegree_induce_hypercubeGraph_finset_of_card_gt hn S hgt).trans
      (le_max_left _ _)

end SimpleGraph

end PaperLib

end SimpleGraphSection

section BooleanFunctionSection

open _root_.BooleanFunction

namespace PaperLib

namespace BooleanFunction

/-- **Sensitivity vs. Degree Theorem (`Fin n`)**: for every Boolean function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$, $\sqrt{\deg(f)} \le s(f)$. -/
theorem sqrt_realDegree_le_booleanSensitivity_fin {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Real.sqrt (realDegree f) ≤ (booleanSensitivity f : ℝ) := by
  refine (SimpleGraph.gotsman_linial_iff (fun m : ℕ ↦ Real.sqrt m)).mp (fun m S hS ↦ ?_) n f
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hpow : (2 : ℝ) ^ ((m : ℤ) - 1) = ((2 ^ (m - 1) : ℕ) : ℝ) := by
      have hm_eq : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      rw [hm_eq, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hS_nat : S.card ≠ 2 ^ (m - 1) := fun heq ↦ hS (by rw [hpow, heq])
    exact SimpleGraph.sqrt_le_partitionMaxDegree_of_card_ne hm S hS_nat

/-- **Sensitivity vs. Degree Theorem**: for every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on any finite index type $\iota$,
$\sqrt{\deg(f)} \le s(f)$. -/
theorem sqrt_realDegree_le_booleanSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    Real.sqrt (realDegree f) ≤ (booleanSensitivity f : ℝ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f' : (Fin (Fintype.card ι) → Bool) → Bool := fun y ↦ f (y ∘ e)
  have hf_eq : f = fun x : ι → Bool ↦ f' (x ∘ e.symm) := by
    ext x; simp [f', Function.comp_def]
  have hsens_eq : booleanSensitivity f = booleanSensitivity f' := by
    have hpt : ∀ x : ι → Bool,
        pointwiseSensitivity f x = pointwiseSensitivity f' (x ∘ e.symm) := fun x ↦ by
      have hcomp : (x ∘ e.symm) ∘ e = x := by ext k; simp
      rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
      refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · rw [mem_sensitiveCoords_iff] at hi ⊢
        have hflip : flipCoord (e i) (x ∘ e.symm) ∘ e = flipCoord i x := by
          ext k
          by_cases hki : k = i
          · subst hki; simp
          · have hne : e k ≠ e i := fun h ↦ hki (e.injective h)
            simp [flipCoord_of_ne _ hki, flipCoord_of_ne _ hne]
        simpa [f', hcomp, hflip] using hi
      · rw [mem_sensitiveCoords_iff] at hj ⊢
        have hflip : flipCoord j (x ∘ e.symm) ∘ e = flipCoord (e.symm j) x := by
          ext k
          by_cases hkj : e k = j
          · have hk_eq : k = e.symm j := e.injective (by simp [hkj])
            subst hk_eq; simp
          · have hk_ne : k ≠ e.symm j := fun h ↦ hkj (by simp [h])
            simp [flipCoord_of_ne _ hkj, flipCoord_of_ne _ hk_ne]
        simpa [f', hcomp, hflip] using hj
    rw [booleanSensitivity_def, booleanSensitivity_def]
    refine le_antisymm (Finset.sup_le fun x _ ↦ (hpt x).le.trans
      (pointwiseSensitivity_le_booleanSensitivity f' _))
      (Finset.sup_le fun y _ ↦ ?_)
    have hy : y = (y ∘ e) ∘ e.symm := by ext j; simp
    rw [hy, ← hpt (y ∘ e)]
    exact pointwiseSensitivity_le_booleanSensitivity f (y ∘ e)
  rw [hf_eq, realDegree_comp_equiv e f', ← hf_eq, hsens_eq]
  exact sqrt_realDegree_le_booleanSensitivity_fin f'

/-- Squared integer form of the sensitivity-degree bound: $\deg(f) \le s(f)^2$ for every Boolean
function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a finite index type $\iota$. -/
theorem realDegree_le_booleanSensitivity_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    realDegree f ≤ booleanSensitivity f ^ 2 := by
  have h := sqrt_realDegree_le_booleanSensitivity f
  have hsq : (Real.sqrt (realDegree f)) ^ 2 ≤ ((booleanSensitivity f : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast hsq

end BooleanFunction

end PaperLib

end BooleanFunctionSection
