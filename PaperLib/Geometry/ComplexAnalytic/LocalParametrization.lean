module

public import PaperLib.Geometry.ComplexAnalytic.WeierstrassProjection

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.Submanifold.Graph
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero

/-!
# Local Weierstrass Sheet Parametrization and Smooth-Locus Density

Subresultant minors of parametric monic polynomials construct a generically nonvanishing
holomorphic discriminant away from which the reduced factor splits into distinct holomorphic root
branches with locally constant multiplicities. Combining these branches with filtered multiset
elementary symmetric discriminants over bounded Weierstrass projections yields local holomorphic
graph sheets and proves, under standard Lean axioms, smooth-locus density in `ℂ^N`.

*:
  `\label{lem:local-param-count-pi-roots}`, `\label{thm:local-param-separable-roots}`,
  `\label{thm:local-param-smooth-sheet-discriminant}`,
  `\label{thm:local-param-smooth-locus-density}`.
-/

public section

open Complex Filter Function Metric Polynomial Real Set Topology
open ContinuousLinearMap (proj)
open scoped Manifold
open PaperLib.Geometry.Complex.Analytic (IsComplexAnalyticSetIn complexAnalyticRegLocus
  isComplexAnalyticSetIn_iff mem_complexAnalyticRegLocus_iff)
open TauCeti (IsAnalyticSubmanifold IsMAnalyticSubmanifold isAnalyticSubmanifold_iff_exists_isOpen
  isMAnalyticSubmanifold_iff_of_continuousLinearEquiv isMAnalyticSubmanifold_model_iff
  isMAnalyticSubmanifold_model_refl_iff)
open TauCeti.Polynomial (analyticAt_eval_monicOfCoeff coeff_monicOfCoeff coeff_monicOfCoeff_self
  eval_monicOfCoeff exists_analyticAt_monicOfCoeff_eq_prod_X_sub_C monic_monicOfCoeff monicOfCoeff
  monicOfCoeff_coeff natDegree_monicOfCoeff)

namespace ComplexAnalytic

/-! ### 1. Multiplicity of `piRoots` and parametric separable root factorization -/

/-- Multiplicity of a tuple `α` in the multiset Cartesian product `piRoots m`. -/
@[simp] theorem count_piRoots {c : ℕ} (m : Fin c → Multiset ℂ) (α : Fin c → ℂ) :
    (piRoots m).count α = ∏ q, (m q).count (α q) := by
  induction c with
  | zero => simp [Subsingleton.elim α 0]
  | succ c ih =>
    rw [piRoots_succ, Multiset.count_bind, Fin.prod_univ_succ]
    have hmap (t : ℂ) : ((piRoots (m ∘ Fin.succ)).map (Fin.cons t)).count α =
        if t = α 0 then (piRoots (m ∘ Fin.succ)).count (Fin.tail α) else 0 := by
      split_ifs with ht
      · subst ht; conv_lhs => rw [← Fin.cons_self_tail α]
        exact Multiset.count_map_eq_count' _ _ (Fin.cons_right_injective _) _
      · refine Multiset.count_eq_zero.2 fun hmem ↦ ht ?_
        obtain ⟨β, _, hβ⟩ := Multiset.mem_map.1 hmem; simpa using congrFun hβ 0
    have hih : (piRoots (m ∘ Fin.succ)).count (Fin.tail α) =
        ∏ i : Fin c, (m i.succ).count (α i.succ) := ih (m ∘ Fin.succ) (Fin.tail α)
    simp_rw [hmap, hih]; set M := ∏ i : Fin c, (m i.succ).count (α i.succ)
    induction m 0 using Multiset.induction_on with
    | empty => simp
    | cons a s ihs =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ihs]; by_cases ha : a = α 0
      · subst ha; simp [add_mul, add_comm]
      · simp [ha, Ne.symm ha]

private theorem analyticOnNhd_subresultantCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : Set V} {p q : V → ℂ[X]} (hp : ∀ k, AnalyticOnNhd ℂ (fun u ↦ (p u).coeff k) B)
    (hq : ∀ k, AnalyticOnNhd ℂ (fun u ↦ (q u).coeff k) B) (m n j k : ℕ) :
    AnalyticOnNhd ℂ (fun u ↦ Polynomial.subresultantCoeff (p u) (q u) m n j k) B := fun u₀ hu₀ ↦ by
  have hentry (i l : Fin ((m - j) + (n - j))) :
      AnalyticAt ℂ (fun u ↦ Polynomial.subresultantCoeffMatrix (p u) (q u) m n j k i l) u₀ :=
    Fin.addCases (fun l ↦ by simp only [Polynomial.subresultantCoeffMatrix_castAdd]; split_ifs <;>
        first | exact hq _ u₀ hu₀ | exact analyticAt_const)
      (fun l ↦ by simp only [Polynomial.subresultantCoeffMatrix_natAdd]; split_ifs <;>
        first | exact hp _ u₀ hu₀ | exact analyticAt_const) l
  have hdet : (fun u ↦ Polynomial.subresultantCoeff (p u) (q u) m n j k) = fun u ↦
      ∑ σ : Equiv.Perm (Fin ((m - j) + (n - j))), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, Polynomial.subresultantCoeffMatrix (p u) (q u) m n j k (σ i) i := funext fun u ↦ by
    rw [Polynomial.subresultantCoeff_def, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]; exact Finset.univ.analyticAt_fun_sum fun σ _ ↦
    analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ ↦ hentry (σ i) i)

private theorem rootMultiplicity_divByMonic_normalize_gcd {P : ℂ[X]} (hP : P.Monic) :
    let G := normalize (EuclideanDomain.gcd P P.derivative); let S := P /ₘ G
    G.Monic ∧ S.Monic ∧ G * S = P ∧
      S.natDegree = P.natDegree - (EuclideanDomain.gcd P P.derivative).natDegree ∧
      (∀ z : ℂ, P.IsRoot z → rootMultiplicity z S = 1) ∧ (∀ z : ℂ, S.IsRoot z ↔ P.IsRoot z) := by
  classical
  dsimp only; set g := EuclideanDomain.gcd P P.derivative; set G := normalize g; set S := P /ₘ G
  have hP_ne := hP.ne_zero
  have hG_monic : G.Monic := monic_normalize fun h ↦ hP_ne (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  have hGS : G * S = P := by
    have hdiv := modByMonic_add_div P G; rwa [(modByMonic_eq_zero_iff_dvd hG_monic).2
      (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_left P P.derivative)), zero_add] at hdiv
  have hS_ne : S ≠ 0 := fun h ↦ hP_ne (by rw [← hGS, h, mul_zero]); have hS_monic : S.Monic := by
    have hlc := congrArg leadingCoeff hGS
    rwa [leadingCoeff_mul, hG_monic.leadingCoeff, one_mul, hP.leadingCoeff] at hlc
  have hS_deg : S.natDegree = P.natDegree - g.natDegree := by
    have hdeg := congrArg natDegree hGS
    rw [natDegree_mul hG_monic.ne_zero hS_ne, natDegree_normalize] at hdeg; omega
  have hmult (z : ℂ) (hz : P.IsRoot z) : rootMultiplicity z S = 1 := by
    set m := rootMultiplicity z P; have hm_pos : 0 < m := (rootMultiplicity_pos hP_ne).2 hz
    obtain ⟨Q, hPQ, hQ_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne z
    have hpow : (X - C z) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hP'_eq : P.derivative = (X - C z) ^ (m - 1) * (C (m : ℂ) * Q + (X - C z) * Q.derivative) :=
      by rw [hPQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
           sub_zero, mul_one, hpow]; ring
    have hdvd_G : (X - C z) ^ (m - 1) ∣ G := dvd_normalize_iff.2
      (EuclideanDomain.dvd_gcd ⟨(X - C z) * Q, by rw [hPQ, hpow, mul_assoc]⟩ ⟨_, hP'_eq⟩)
    have hndvd_G : ¬ (X - C z) ^ m ∣ G := fun hdvd ↦ by
      have hdvd_P' := dvd_trans hdvd
        (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_right P P.derivative))
      rw [hP'_eq, hpow] at hdvd_P'; have hev := dvd_iff_isRoot.1
        ((mul_dvd_mul_iff_left (pow_ne_zero (m - 1) (X_sub_C_ne_zero z))).1 hdvd_P')
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul,
        add_zero] at hev
      exact mul_ne_zero (Nat.cast_ne_zero.2 hm_pos.ne') (fun h0 ↦ hQ_ndvd (dvd_iff_isRoot.2 h0)) hev
    have hle_G := (le_rootMultiplicity_iff hG_monic.ne_zero).2 hdvd_G
    have hlt_G : ¬ m ≤ rootMultiplicity z G :=
      fun hle ↦ hndvd_G ((le_rootMultiplicity_iff hG_monic.ne_zero).1 hle)
    have hm_eq : m = rootMultiplicity z G + rootMultiplicity z S := by
      change rootMultiplicity z P = _; rw [← hGS]
      exact rootMultiplicity_mul (mul_ne_zero hG_monic.ne_zero hS_ne)
    omega
  exact ⟨hG_monic, hS_monic, hGS, hS_deg, hmult, fun z ↦
    ⟨fun hzS ↦ by rw [IsRoot.def, ← hGS, eval_mul, hzS.eq_zero, mul_zero],
     fun hzP ↦ (rootMultiplicity_pos hS_ne).1 (by rw [hmult z hzP]; exact Nat.zero_lt_one)⟩⟩

private theorem count_roots_prod_X_sub_C_pow {e : ℕ} (z : Fin e → ℂ) (μ : Fin e → ℕ) (w : ℂ) :
    (∏ j : Fin e, (X - C (z j)) ^ μ j).roots.count w = ∑ j : Fin e, if w = z j then μ j else 0 := by
  have hprod : ∏ j : Fin e, (X - C (z j)) ^ μ j = ((Finset.univ.val.bind fun j : Fin e ↦
      Multiset.replicate (μ j) (z j)).map fun a ↦ X - C a).prod := by
    rw [Multiset.map_bind, Multiset.prod_bind]
    simp only [Multiset.map_replicate, Multiset.prod_replicate]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_bind]
  simp_rw [Multiset.count_replicate, eq_comm]; rfl

/-- Generic parametric separable root factorization: for a monic degree-`d` polynomial with
coefficients holomorphic on an open nonempty subset `B ⊆ V`, there is a holomorphic scalar function
`δ` not identically zero on `B` away from whose zeros the distinct roots move holomorphically with
locally constant positive multiplicities. -/
theorem exists_analyticOnNhd_separable_roots
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {B : Set V}
    (hB : IsOpen B) (hBne : B.Nonempty) {d : ℕ} (hd : 0 < d) {a : Fin d → V → ℂ}
    (ha : ∀ k, AnalyticOnNhd ℂ (a k) B) :
    ∃ δ : V → ℂ, AnalyticOnNhd ℂ δ B ∧ (∃ u ∈ B, δ u ≠ 0) ∧ ∀ u₁ ∈ B, δ u₁ ≠ 0 →
      ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (W : Set V) (ψ : Fin e → V → ℂ),
        (∀ j, 0 < μ j) ∧ IsOpen W ∧ u₁ ∈ W ∧ W ⊆ B ∧ (∀ j, AnalyticOnNhd ℂ (ψ j) W) ∧
        (∀ u ∈ W, Function.Injective (fun j ↦ ψ j u)) ∧
        ∀ u ∈ W, TauCeti.Polynomial.monicOfCoeff (fun k ↦ a k u) =
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (ψ j u)) ^ μ j := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1; obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨fun _ ↦ 1, analyticOnNhd_const, ⟨u₀, hu₀, one_ne_zero⟩, fun u₁ hu₁ _ ↦
      ⟨1, Nat.zero_lt_one, fun _ ↦ 1, B, fun _ u ↦ -a 0 u, fun _ ↦ Nat.zero_lt_one, hB, hu₁,
        Subset.rfl, fun _ u hu ↦ (ha 0 u hu).neg, fun _ _ i j _ ↦ Subsingleton.elim i j,
        fun u _ ↦ Polynomial.funext fun z ↦ by simp [eval_monicOfCoeff, sub_neg_eq_add]⟩⟩
  · let P (u : V) : ℂ[X] := monicOfCoeff fun k ↦ a k u
    have hP_monic (u : V) : (P u).Monic := monic_monicOfCoeff _
    have hP_deg (u : V) : (P u).natDegree = d := natDegree_monicOfCoeff _
    have hP_ne (u : V) : P u ≠ 0 := (hP_monic u).ne_zero
    have hP'_coeff_top (u : V) : (P u).derivative.coeff (d - 1) = (d : ℂ) := by
      have hk := Nat.sub_add_cancel hd
      rw [coeff_derivative, hk, coeff_monicOfCoeff_self, one_mul]; exact_mod_cast hk
    have hP'_deg (u : V) : (P u).derivative.natDegree = d - 1 := natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_derivative_le (P u)).trans_eq (congrArg (· - 1) (hP_deg u)))
      (by rw [hP'_coeff_top]; exact Nat.cast_ne_zero.2 hd.ne')
    have hP'_ne (u : V) : (P u).derivative ≠ 0 := fun h ↦ by
      have h0 := congrArg (·.coeff (d - 1)) h
      rw [hP'_coeff_top, coeff_zero] at h0; exact Nat.cast_ne_zero.2 hd.ne' h0
    have hP_coeff_an (k : ℕ) : AnalyticOnNhd ℂ (fun u ↦ (P u).coeff k) B := by
      rcases lt_trichotomy k d with hk | rfl | hk
      · simpa only [P, coeff_monicOfCoeff _ ⟨k, hk⟩] using ha ⟨k, hk⟩
      · simpa only [P, coeff_monicOfCoeff_self] using analyticOnNhd_const
      · exact (analyticOnNhd_const (v := (0 : ℂ))).congr hB fun u _ ↦
          (coeff_eq_zero_of_natDegree_lt (by rw [hP_deg u]; exact hk)).symm
    have hP'_coeff_an (k : ℕ) : AnalyticOnNhd ℂ (fun u ↦ (P u).derivative.coeff k) B := by
      simpa only [coeff_derivative] using (hP_coeff_an (k + 1)).mul analyticOnNhd_const
    obtain ⟨u₀, hu₀B⟩ := hBne
    have hex_psc : ∃ j, j < d ∧ ∃ u ∈ B, Polynomial.psc (P u) (P u).derivative d (d - 1) j ≠ 0 :=
      ⟨(EuclideanDomain.gcd (P u₀) (P u₀).derivative).natDegree,
        (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) (hP'_ne u₀)).trans_lt
          (by rw [hP'_deg]; omega),
        u₀, hu₀B, Polynomial.psc_natDegree_gcd_ne_zero (hP_ne u₀) (hP_deg u₀) (hP'_deg u₀).le⟩
    let j₀ := Nat.find hex_psc; obtain ⟨hj₀_lt, u_nz, hu_nzB, hpsc_nz⟩ := Nat.find_spec hex_psc
    have hj₀_min (i : ℕ) (hi : i < j₀) (u : V) (hu : u ∈ B) :
        Polynomial.psc (P u) (P u).derivative d (d - 1) i = 0 := by
      by_contra hne; exact Nat.find_min hex_psc hi ⟨hi.trans hj₀_lt, u, hu, hne⟩
    let δ (u : V) : ℂ := Polynomial.psc (P u) (P u).derivative d (d - 1) j₀
    have hδ_an : AnalyticOnNhd ℂ δ B := by
      simpa only [δ, Polynomial.subresultantCoeff_self] using
        analyticOnNhd_subresultantCoeff hP_coeff_an hP'_coeff_an d (d - 1) j₀ j₀
    refine ⟨δ, hδ_an, ⟨u_nz, hu_nzB, hpsc_nz⟩, fun u₁ hu₁B hδu₁ ↦ ?_⟩
    let W₁ : Set V := {u ∈ B | δ u ≠ 0}
    have hW₁_open : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun u hu ↦
      inter_mem (hB.mem_nhds hu.1) ((hδ_an u hu.1).continuousAt.eventually_ne hu.2)
    have hW₁_sub : W₁ ⊆ B := fun _ hu ↦ hu.1; have hu₁W₁ : u₁ ∈ W₁ := ⟨hu₁B, hδu₁⟩
    have hgcd_deg {u : V} (hu : u ∈ W₁) :
        (EuclideanDomain.gcd (P u) (P u).derivative).natDegree = j₀ :=
      (Polynomial.natDegree_gcd_eq_iff_psc (P u) (P u).derivative j₀).2
        ⟨by simpa only [hP_deg, hP'_deg] using hu.2,
          fun i hi ↦ by simpa only [hP_deg, hP'_deg] using hj₀_min i hi u hu.1⟩
    let G (u : V) : ℂ[X] := normalize (EuclideanDomain.gcd (P u) (P u).derivative)
    let S (u : V) : ℂ[X] := P u /ₘ G u; let e : ℕ := d - j₀
    have he_pos : 0 < e := Nat.sub_pos_of_lt hj₀_lt
    have hGS_props (u : V) := rootMultiplicity_divByMonic_normalize_gcd (hP_monic u)
    have hG_deg {u : V} (hu : u ∈ W₁) : (G u).natDegree = j₀ :=
      natDegree_normalize.trans (hgcd_deg hu)
    have hS_deg {u : V} (hu : u ∈ W₁) : (S u).natDegree = e := by
      simpa only [S, G, e, hP_deg, hgcd_deg hu] using (hGS_props u).2.2.2.1
    have hG_an (k : ℕ) : AnalyticOnNhd ℂ (fun u ↦ (G u).coeff k) W₁ := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj₀_lt) with hj₀_strict | hj₀_top
      · rcases le_or_gt k j₀ with hk | hk
        · have hj_min : j₀ < min d (d - 1) := by omega
          refine (show AnalyticOnNhd ℂ (fun u ↦
              Polynomial.subresultantCoeff (P u) (P u).derivative d (d - 1) j₀ k / δ u) W₁ from
            fun u hu ↦
              (analyticOnNhd_subresultantCoeff hP_coeff_an hP'_coeff_an d (d - 1) j₀ k u hu.1).div
                (hδ_an u hu.1) hu.2).congr hW₁_open fun u hu ↦ ?_
          have hsr := Polynomial.subresultant_natDegree_gcd (p := P u) (q := (P u).derivative)
            (hP_deg u).le (hP'_deg u).le (by rw [hgcd_deg hu]; exact hj_min)
          rw [hgcd_deg hu] at hsr; have hc := congrArg (·.coeff k) hsr
          rw [Polynomial.coeff_subresultant, ite_eq_left ⟨hj_min, hk⟩, coeff_C_mul] at hc
          exact (eq_div_of_mul_eq hu.2 (by simpa only [δ, G, mul_comm] using hc.symm)).symm
        · exact (analyticOnNhd_const (v := (0 : ℂ))).congr hW₁_open fun u hu ↦
            (coeff_eq_zero_of_natDegree_lt (by rw [hG_deg hu]; exact hk)).symm
      · refine ((analyticOnNhd_const (v := (d : ℂ)⁻¹)).mul
            ((hP'_coeff_an k).mono hW₁_sub)).congr hW₁_open fun u hu ↦ ?_
        have hlc := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hGS_props u).1
          (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_right (P u) (P u).derivative))
          (by rw [hG_deg hu, hP'_deg]; omega)
        have htop : (P u).derivative.leadingCoeff = (d : ℂ) := by
          rw [leadingCoeff, hP'_deg, hP'_coeff_top]
        have hc := congrArg (·.coeff k) (htop ▸ hlc); rw [coeff_C_mul] at hc
        exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 hd.ne')).2 hc
    have hS_an_aux : ∀ m ≤ e, AnalyticOnNhd ℂ (fun u ↦ (S u).coeff (e - m)) W₁ := by
      intro m; induction m using Nat.strongRecOn with | ind m ih =>
      intro hm; rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · exact (analyticOnNhd_const (v := (1 : ℂ))).congr hW₁_open fun u hu ↦ by
          rw [Nat.sub_zero, ← hS_deg hu, (hGS_props u).2.1.coeff_natDegree]
      · set k := e - m; let rem := (Finset.range (j₀ + k + 1)).erase k
        have hsum_an : AnalyticOnNhd ℂ
            (fun u ↦ ∑ b ∈ rem, (S u).coeff b * (G u).coeff (j₀ + k - b)) W₁ := fun u hu ↦
          rem.analyticAt_fun_sum fun b hb ↦ by
            have hb_le := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase hb))
            by_cases hb_mid : k < b ∧ b ≤ e
            · exact ((by omega : e - (e - b) = b) ▸ ih (e - b) (by omega) (by omega) u hu).mul
                (hG_an (j₀ + k - b) u hu)
            · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
              filter_upwards [hW₁_open.mem_nhds hu] with u' hu'
              rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with hbk | hkb
              · rw [coeff_eq_zero_of_natDegree_lt (p := G u') (by rw [hG_deg hu']; omega), mul_zero]
              · rw [coeff_eq_zero_of_natDegree_lt (p := S u') (by rw [hS_deg hu']; omega), zero_mul]
        refine (((hP_coeff_an (j₀ + k)).mono hW₁_sub).sub hsum_an).congr hW₁_open fun u hu ↦ ?_
        have hmul := congrArg (·.coeff (j₀ + k)) ((mul_comm (S u) (G u)).trans (hGS_props u).2.2.1)
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : k < j₀ + k + 1))] at hmul
        have hlead : (S u).coeff k * (G u).coeff (j₀ + k - k) = (S u).coeff k := by
          rw [Nat.add_sub_cancel, ← hG_deg hu, (hGS_props u).1.coeff_natDegree, mul_one]
        rw [hlead] at hmul; exact (eq_sub_of_add_eq hmul).symm
    have hS_coeff_an (k : Fin e) : AnalyticOnNhd ℂ (fun u ↦ (S u).coeff (k : ℕ)) W₁ :=
      (by omega : e - (e - (k : ℕ)) = k) ▸ hS_an_aux (e - k) (Nat.sub_le e k)
    have hSu₁_nodup : (S u₁).roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun z ↦ by
      by_cases hz : (S u₁).IsRoot z
      · rw [count_roots, (hGS_props u₁).2.2.2.2.1 z (((hGS_props u₁).2.2.2.2.2 z).1 hz)]
      · rw [Multiset.count_eq_zero.2 fun hm ↦ hz ((mem_roots (hGS_props u₁).2.1.ne_zero).1 hm)]
        exact Nat.zero_le 1
    have hSu₁_card : (S u₁).roots.toFinset.card = e := by
      rw [Multiset.toFinset_card_of_nodup hSu₁_nodup,
        splits_iff_card_roots.1 (IsAlgClosed.splits (S u₁)), hS_deg hu₁W₁]
    let eqv := (S u₁).roots.toFinset.equivFinOfCardEq hSu₁_card
    let z₀ (j : Fin e) : ℂ := (eqv.symm j).1
    have hz₀_inj : Injective z₀ := fun _ _ hij ↦ eqv.symm.injective (Subtype.ext hij)
    have hz₀_root (j : Fin e) : (S u₁).IsRoot (z₀ j) :=
      (mem_roots (hGS_props u₁).2.1.ne_zero).1 (Multiset.mem_toFinset.1 (eqv.symm j).2)
    let c_S (u : V) : Fin e → ℂ := fun k ↦ (S u).coeff (k : ℕ)
    have hc_S_eq {u : V} (hu : u ∈ W₁) : monicOfCoeff (c_S u) = S u :=
      monicOfCoeff_coeff (hGS_props u).2.1 (hS_deg hu)
    have hc_Su₁ : monicOfCoeff (c_S u₁) = ∏ j : Fin e, (X - C (z₀ j)) :=
      (hc_S_eq hu₁W₁).trans <| (Sym.toMonic_ofFn_eq_of_forall_isRoot (p := S u₁)
        (hGS_props u₁).2.1 (hS_deg hu₁W₁) hz₀_inj hz₀_root).symm.trans (Sym.toMonic_ofFn z₀)
    obtain ⟨Ψ, hΨ₀, hΨ_an, hΨ_ev⟩ := exists_analyticAt_monicOfCoeff_eq_prod_X_sub_C hz₀_inj hc_Su₁
    let ψ (j : Fin e) (u : V) : ℂ := Ψ (c_S u) j
    have hc_S_an : AnalyticAt ℂ c_S u₁ := AnalyticAt.pi fun k ↦ hS_coeff_an k u₁ hu₁W₁
    have hψ_at (j : Fin e) : AnalyticAt ℂ (ψ j) u₁ :=
      ((proj (R := ℂ) (φ := fun _ : Fin e ↦ ℂ) j).analyticAt _).comp (hΨ_an.comp hc_S_an)
    have hψ₀ (j : Fin e) : ψ j u₁ = z₀ j := congrFun hΨ₀ j
    obtain ⟨ε, hε, hε_sep⟩ : ∃ ε > 0, ∀ i j : Fin e, i ≠ j → 2 * ε < dist (z₀ i) (z₀ j) :=
      (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <| eventually_all.2 fun i ↦
        eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hij ↦
          (eventually_lt_nhds (half_pos (dist_pos.2 (hz₀_inj.ne hij)))).mono
            fun _ _ ↦ by linarith).exists (f := 𝓝[>] 0)
    have hsphere (j : Fin e) (_ : Fin 1) (ζ : ℂ) (hζ : ζ ∈ sphere (z₀ j) ε) :
        (P u₁).eval ζ ≠ 0 := fun h0 ↦ by
      have hS0 : (S u₁).eval ζ = 0 := ((hGS_props u₁).2.2.2.2.2 ζ).2 h0
      rw [(hc_S_eq hu₁W₁).symm.trans hc_Su₁, eval_prod, Finset.prod_eq_zero_iff] at hS0
      obtain ⟨i, -, hi0⟩ := hS0
      have hζi : ζ = z₀ i := sub_eq_zero.1 (by simpa using hi0); rw [mem_sphere, hζi] at hζ
      rcases eq_or_ne i j with rfl | hij
      · rw [dist_self] at hζ; linarith
      · linarith [hε_sep i j hij]
    let μ (j : Fin e) : ℕ := (((P u₁).roots).filter (· ∈ ball (z₀ j) ε)).card
    have hcard_ev (j : Fin e) :
        ∀ᶠ u in 𝓝 u₁, (((P u).roots).filter (· ∈ ball (z₀ j) ε)).card = μ j := by
      simpa only [card_piRoots, Fin.prod_univ_one] using eventually_card_piRoots_filter_eq (c := 1)
        (d := fun _ ↦ d) (a := fun _ k ↦ a k) (w := fun _ ↦ z₀ j) (r := fun _ ↦ ε) (fun _ ↦ hε)
        (fun _ k ↦ ha k u₁ hu₁B) (hsphere j)
    have hS_ev : ∀ᶠ u in 𝓝 u₁, S u = ∏ j : Fin e, (X - C (ψ j u)) ∧ Injective (fun j ↦ ψ j u) := by
      filter_upwards [hW₁_open.mem_nhds hu₁W₁, hc_S_an.continuousAt.tendsto.eventually hΨ_ev]
        with u huW₁ hΨu using by simpa only [hc_S_eq huW₁] using hΨu
    have hψ_ball_ev (j : Fin e) : ∀ᶠ u in 𝓝 u₁, ψ j u ∈ ball (z₀ j) ε := by
      have h := (hψ_at j).continuousAt.eventually (ball_mem_nhds (ψ j u₁) hε); rwa [hψ₀ j] at h
    obtain ⟨ρ_W, hρ_W, hW_ball⟩ := Metric.mem_nhds_iff.1 <|
      Filter.Eventually.and (hW₁_open.mem_nhds hu₁W₁) <|
        (eventually_all.2 fun j ↦ (hψ_at j).eventually_analyticAt).and <| hS_ev.and <|
          (eventually_all.2 hψ_ball_ev).and (eventually_all.2 hcard_ev)
    let W := ball u₁ ρ_W; have hfilter_eq {u : V} (hu : u ∈ W) (j : Fin e) :
        (((P u).roots).filter (· ∈ ball (z₀ j) ε)).card = rootMultiplicity (ψ j u) (P u) := by
      obtain ⟨_, _, ⟨hSu_prod, _⟩, hψ_ball, _⟩ := hW_ball hu
      have hflt : ((P u).roots).filter (· ∈ ball (z₀ j) ε) = ((P u).roots).filter (ψ j u = ·) :=
        Multiset.filter_congr fun w hw ↦ by
          have hwS : (S u).eval w = 0 := ((hGS_props u).2.2.2.2.2 w).2 ((mem_roots (hP_ne u)).1 hw)
          rw [hSu_prod, eval_prod, Finset.prod_eq_zero_iff] at hwS
          obtain ⟨i, -, hi0⟩ := hwS; have hwi : w = ψ i u := sub_eq_zero.1 (by simpa using hi0)
          subst hwi; refine ⟨fun hball ↦ ?_, fun heq ↦ heq ▸ hψ_ball j⟩
          by_contra hne; linarith [hε_sep j i (fun h ↦ hne (congrArg (ψ · u) h)),
            dist_triangle_left (z₀ j) (z₀ i) (ψ i u), mem_ball.1 hball, mem_ball.1 (hψ_ball i)]
      rw [hflt, ← Multiset.count_eq_card_filter_eq, count_roots]
    have hμ_pos (j : Fin e) : 0 < μ j := by
      have hrm := (hW_ball (mem_ball_self hρ_W)).2.2.2.2 j
      rw [hfilter_eq (mem_ball_self hρ_W) j, hψ₀ j] at hrm; rw [← hrm]
      exact (rootMultiplicity_pos (hP_ne u₁)).2 (((hGS_props u₁).2.2.2.2.2 (z₀ j)).1 (hz₀_root j))
    refine ⟨e, he_pos, μ, W, ψ, hμ_pos, isOpen_ball, mem_ball_self hρ_W,
      fun u hu ↦ hW₁_sub (hW_ball hu).1, fun j u hu ↦ (hW_ball hu).2.1 j,
      fun u hu ↦ (hW_ball hu).2.2.1.2, fun u hu ↦ ?_⟩
    obtain ⟨_, _, ⟨hSu_prod, hψ_inj⟩, _, hμ_eq⟩ := hW_ball hu
    have hroots_eq : (P u).roots = (∏ j : Fin e, (X - C (ψ j u)) ^ μ j).roots := by
      ext w; rw [count_roots, count_roots_prod_X_sub_C_pow]; by_cases hex : ∃ j : Fin e, w = ψ j u
      · obtain ⟨j, rfl⟩ := hex
        have hif (i : Fin e) : (ψ j u = ψ i u) = (j = i) := propext hψ_inj.eq_iff
        simp [(hfilter_eq hu j).symm.trans (hμ_eq j), hif]
      · push Not at hex; have hnroot : ¬ (P u).IsRoot w := fun hwP ↦ by
          have hwS : (S u).eval w = 0 := ((hGS_props u).2.2.2.2.2 w).2 hwP
          rw [hSu_prod, eval_prod, Finset.prod_eq_zero_iff] at hwS
          obtain ⟨j, -, hj0⟩ := hwS; exact hex j (sub_eq_zero.1 (by simpa using hj0))
        simp [rootMultiplicity_eq_zero hnroot, hex]
    change P u = _; rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP_monic u)
        (splits_iff_card_roots.1 (IsAlgClosed.splits (P u))), hroots_eq,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _)
        (splits_iff_card_roots.1 (IsAlgClosed.splits _))]

/-! ### 2. Generic smooth-sheet discriminant over an interior base point -/

private theorem esymm_cons_succ {R : Type*} [CommSemiring R] (a : R) (L : Multiset R) (n : ℕ) :
    (a ::ₘ L).esymm (n + 1) = L.esymm (n + 1) + a * L.esymm n := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    ← Multiset.esymm, Multiset.map_map]
  simp only [comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]; rfl

private theorem esymm_eq_esymm_filter_ne_zero {R : Type*} [CommSemiring R] [DecidableEq R]
    (L : Multiset R) : ∀ m : ℕ, L.esymm m = (L.filter (fun x ↦ x ≠ 0)).esymm m := by
  induction L using Multiset.induction_on with
  | empty => intro m; simp
  | cons a L ih =>
    by_cases ha : a = 0
    · subst ha; intro m
      rw [Multiset.filter_cons_of_neg (p := fun x ↦ x ≠ 0) L (not_not.2 rfl), ← ih m]
      cases m with | zero => simp | succ n => rw [esymm_cons_succ, zero_mul, add_zero]
    · intro m; rw [Multiset.filter_cons_of_pos (p := fun x ↦ x ≠ 0) L ha]
      cases m with | zero => simp | succ n => simp [esymm_cons_succ, ih]

private theorem esymm_map_ringHom {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) (L : Multiset R₁) (m : ℕ) : (L.map φ).esymm m = φ (L.esymm m) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_prod,
    map_multiset_sum]

private theorem exists_ne_zero_finset_prod {m : ℕ} {B₀ : Set (Fin m → ℂ)} (hB₀_open : IsOpen B₀)
    (hB₀_conn : IsPreconnected B₀) (hB₀_ne : B₀.Nonempty) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → ℂ) → ℂ} (hf_an : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) B₀)
    (hf_nz : ∀ i ∈ s, ∃ u ∈ B₀, f i u ≠ 0) : ∃ u ∈ B₀, (∏ i ∈ s, f i u) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨u₀, hu₀⟩ := hB₀_ne; exact ⟨u₀, hu₀, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u₁, hu₁, hfa⟩ := hf_nz a (Finset.mem_insert_self a s)
    obtain ⟨u₂, hu₂, hprod⟩ := ih (fun i hi ↦ hf_an i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_nz i (Finset.mem_insert_of_mem hi))
    by_contra! hall; have h_ev : (fun u ↦ ∏ i ∈ s, f i u) =ᶠ[𝓝 u₁] 0 := by
      filter_upwards [hB₀_open.mem_nhds hu₁,
        (hf_an a (Finset.mem_insert_self a s) u₁ hu₁).continuousAt.eventually_ne hfa] with u hu hne
      exact (mul_eq_zero.1 ((Finset.prod_insert ha).symm.trans (hall u hu))).resolve_left hne
    exact hprod ((s.analyticOnNhd_fun_prod fun i hi ↦
      hf_an i (Finset.mem_insert_of_mem hi)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hB₀_conn hu₁ h_ev hu₂)

private theorem apply_eq_of_locally_eq_on_preconnected {X α : Type*} [TopologicalSpace X]
    {B₀ : Set X} (hB₀_open : IsOpen B₀) (hB₀_conn : IsPreconnected B₀) {u₀ : X} (hu₀ : u₀ ∈ B₀)
    {g : X → α} (hg : ∀ u ∈ B₀, ∀ᶠ u' in 𝓝 u, g u' = g u) {u : X} (hu : u ∈ B₀) : g u = g u₀ := by
  classical
  by_contra hne
  let U₁ : Set X := {x | x ∈ B₀ ∧ g x = g u₀}; let U₂ : Set X := {x | x ∈ B₀ ∧ g x ≠ g u₀}
  have hU₁ : IsOpen U₁ := isOpen_iff_eventually.2 fun x hx ↦
    Filter.Eventually.and (hB₀_open.mem_nhds hx.1) ((hg x hx.1).mono fun _ hy ↦ hy.trans hx.2)
  have hU₂ : IsOpen U₂ := isOpen_iff_eventually.2 fun x hx ↦
    Filter.Eventually.and (hB₀_open.mem_nhds hx.1) ((hg x hx.1).mono fun _ hy ↦ hy.symm ▸ hx.2)
  obtain ⟨_, -, hx₁, hx₂⟩ := hB₀_conn U₁ U₂ hU₁ hU₂
    (fun x hx ↦ if h : g x = g u₀ then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩)
    ⟨u₀, hu₀, hu₀, rfl⟩ ⟨u, hu, hu, hne⟩
  exact hx₂.2 hx₁.2

/-- Generic smooth-sheet discriminant theorem: near any base point `u₀` in the interior of
`baseCoords c m '' Z` for a bounded Weierstrass analytic set `Z`, there exist an open ball
`ball u₀ ρ ⊆ B ∩ baseCoords c m '' Z` and a holomorphic function `Δ` not identically zero on
`ball u₀ ρ` outside whose zero locus `Z` is an `m`-dimensional complex-analytic submanifold. -/
theorem IsWeierstrassBounded.exists_open_base_smooth_sheet_discriminant
    {c m : ℕ} {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    {u₀ : Fin m → ℂ} (hZ : IsWeierstrassBounded c m Z B w₀ R)
    (hu₀ : u₀ ∈ interior (baseCoords c m '' Z)) :
    ∃ (ρ : ℝ) (Δ : (Fin m → ℂ) → ℂ),
      0 < ρ ∧ Metric.ball u₀ ρ ⊆ B ∧ Metric.ball u₀ ρ ⊆ baseCoords c m '' Z ∧
      AnalyticOnNhd ℂ Δ (Metric.ball u₀ ρ) ∧ (∃ u ∈ Metric.ball u₀ ρ, Δ u ≠ 0) ∧
      TauCeti.IsAnalyticSubmanifold m
        {v ∈ Z | baseCoords c m v ∈ Metric.ball u₀ ρ ∧ Δ (baseCoords c m v) ≠ 0} := by
  classical
  obtain ⟨v₀_base, hv₀Z, rfl⟩ := interior_subset hu₀
  set u₀ := baseCoords c m v₀_base; have hu₀B : u₀ ∈ B := hZ.baseCoords_mem hv₀Z
  choose d hd a ha_an ha_root ha_van using hZ.exists_monic
  let P (q : Fin c) (u : Fin m → ℂ) : ℂ[X] := monicOfCoeff fun k ↦ a q k u
  let T (q : Fin c) : Finset ℂ := (P q u₀).roots.toFinset; let S_tup := Fintype.piFinset T
  have hloc_Z (β : S_tup) : ∃ (ε : ℝ) (_ : 0 < ε) (n : ℕ)
      (f : Fin n → ((Fin c → ℂ) × (Fin m → ℂ)) → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) (ball β.1 ε ×ˢ ball u₀ ε)) ∧
      ((splitCoords c m).symm ⁻¹' Z) ∩ (ball β.1 ε ×ˢ ball u₀ ε) =
        {y | ∀ i, f i y = 0} ∩ (ball β.1 ε ×ˢ ball u₀ ε) := by
    have hp_cyl : (splitCoords c m).symm (β.1, u₀) ∈ weierstrassCylinder c m B w₀ R :=
      mem_weierstrassCylinder.2 ⟨by simp [hu₀B], fun q ↦ by
        simp only [fiberCoords_apply, splitCoords_symm_castAdd]
        exact closedBall_subset_ball (half_lt_self (hZ.radius_pos q)) (ha_root q u₀ hu₀B _ <|
          (mem_roots (monic_monicOfCoeff _).ne_zero).1 <|
            Multiset.mem_toFinset.1 (Fintype.mem_piFinset.1 β.2 q))⟩
    obtain ⟨W, hW_open, hβW, n, f, hf_an, hW_eq⟩ :=
      (((isComplexAnalyticSetIn_iff.1 hZ.isComplexAnalyticSetIn).2 _ hp_cyl).preimage
        ((splitCoords c m).symm.analyticAt _)).exists_isOpen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW_open (β.1, u₀) hβW
    rw [← ball_prod_same] at hball; exact ⟨ε, hε, n, f, fun i ↦ (hf_an i).mono hball,
      by rw [← inter_eq_self_of_subset_right hball, ← inter_assoc, hW_eq, inter_assoc]⟩
  choose ε_β hε_β r_β f_β hf_β hZ_β using hloc_Z
  obtain ⟨r, hr, hr_ε, hr_sep⟩ : ∃ r > 0, (∀ β : S_tup, r < ε_β β) ∧
      ∀ q, ∀ z ∈ T q, ∀ z' ∈ T q, z ≠ z' → 2 * r < dist z z' :=
    (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <|
      (eventually_all.2 fun β ↦ eventually_lt_nhds (hε_β β)).and <| eventually_all.2 fun q ↦
        (eventually_all_finset (T q)).2 fun z _ ↦ (eventually_all_finset (T q)).2 fun z' _ ↦
          eventually_imp_distrib_left.2 fun hne ↦
            (eventually_lt_nhds (half_pos (dist_pos.2 hne))).mono fun _ _ ↦ by linarith).exists
      (f := 𝓝[>] 0)
  have hroot_loc : ∀ᶠ u in 𝓝 u₀, ∀ q w, (P q u).eval w = 0 → ∃ z ∈ T q, w ∈ ball z r := by
    have hcomp (q : Fin c) : ∀ᶠ u in 𝓝 u₀,
        ∀ ζ ∈ closedBall (w₀ q) (R q / 2) \ ⋃ z ∈ T q, ball z r, (P q u).eval ζ ≠ 0 :=
      ((isCompact_closedBall _ _).diff
        (isOpen_biUnion fun _ _ ↦ isOpen_ball)).eventually_forall_of_forall_eventually fun ζ hζ ↦
        ((analyticAt_eval_monicOfCoeff ((fun k ↦ a q k u₀), ζ)).comp_of_eq
          (((AnalyticAt.pi fun k ↦ ha_an q k u₀ hu₀B).comp_of_eq (analyticAt_fst (𝕜 := ℂ))
            rfl).prod (analyticAt_snd (𝕜 := ℂ))) rfl).continuousAt.eventually_ne fun h0 ↦
          hζ.2 <| mem_iUnion₂.2 ⟨ζ, Multiset.mem_toFinset.2
            ((mem_roots (monic_monicOfCoeff _).ne_zero).2 h0), mem_ball_self hr⟩
    filter_upwards [hZ.isOpen_base.mem_nhds hu₀B, eventually_all.2 hcomp] with u huB hu_ne q w hw
    by_contra! hnot; exact hu_ne q w ⟨ha_root q u huB w hw, by simpa using hnot⟩ hw
  obtain ⟨ρ, hρ, hB₀_props⟩ := Metric.mem_nhds_iff.1 <| Filter.Eventually.and
    (isOpen_interior.mem_nhds hu₀) <| (eventually_all.2 fun β ↦ ball_mem_nhds u₀ (hε_β β)).and
      hroot_loc
  let B₀ := ball u₀ ρ; have hu₀B₀ : u₀ ∈ B₀ := mem_ball_self hρ
  have hB₀_img : B₀ ⊆ baseCoords c m '' Z := fun _ hu ↦ interior_subset (hB₀_props hu).1
  have hB₀_B : B₀ ⊆ B := hB₀_img.trans (image_subset_iff.2 fun _ hv ↦ hZ.baseCoords_mem hv)
  have hB₀_conn : IsPreconnected B₀ := (convex_ball u₀ ρ).isPreconnected
  have hsphere_B₀ {u : Fin m → ℂ} (hu : u ∈ B₀) (β : S_tup) (q : Fin c) (ζ : ℂ)
      (hζ : ζ ∈ sphere (β.1 q) r) : (P q u).eval ζ ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hzT, hzb⟩ := (hB₀_props hu).2.2 q ζ h0; rw [mem_sphere] at hζ
    rcases eq_or_ne z (β.1 q) with rfl | hne
    · linarith [mem_ball.1 hzb]
    · linarith [hr_sep q z hzT (β.1 q) (Fintype.mem_piFinset.1 β.2 q) hne,
        dist_triangle_left z (β.1 q) ζ, mem_ball.1 hzb]
  let M (β : S_tup) (u : Fin m → ℂ) : Multiset (Fin c → ℂ) :=
    piRoots fun q ↦ ((P q u).roots).filter (· ∈ ball (β.1 q) r)
  have hM_card (β : S_tup) {u : Fin m → ℂ} (hu : u ∈ B₀) : (M β u).card = (M β u₀).card :=
    apply_eq_of_locally_eq_on_preconnected isOpen_ball hB₀_conn hu₀B₀
      (fun u' hu' ↦ eventually_card_piRoots_filter_eq (fun _ ↦ hr)
        (fun q k ↦ ha_an q k u' (hB₀_B hu')) (hsphere_B₀ hu' β)) hu
  choose δ_sep hδ_sep_an hδ_sep_nz hδ_sep_loc using fun q : Fin c ↦
    exists_analyticOnNhd_separable_roots isOpen_ball ⟨u₀, hu₀B₀⟩ (hd q)
      fun k ↦ (ha_an q k).mono hB₀_B
  let Q_β (β : S_tup) (u : Fin m → ℂ) (α : Fin c → ℂ) : ℂ[X] :=
    ∑ i : Fin (r_β β), C (f_β β i (α, u)) * X ^ (i : ℕ)
  have hQ_zero (β : S_tup) (u : Fin m → ℂ) (α : Fin c → ℂ) :
      (∀ i, f_β β i (α, u) = 0) ↔ Q_β β u α = 0 := ⟨fun h ↦ by simp [Q_β, h], fun h i ↦ by
    simpa [Q_β, coeff_C_mul, coeff_X_pow, Fin.val_inj] using congrArg (·.coeff (i : ℕ)) h⟩
  let L_β (β : S_tup) (u : Fin m → ℂ) : Multiset ℂ[X] := (M β u).map (Q_β β u)
  let nz_β (β : S_tup) (u : Fin m → ℂ) : ℕ := ((L_β β u).filter (fun x ↦ x ≠ 0)).card
  have hΔ_β_exists (β : S_tup) : ∃ (C_b : ℕ) (Δ_b : (Fin m → ℂ) → ℂ),
      AnalyticOnNhd ℂ Δ_b B₀ ∧ (∃ u ∈ B₀, Δ_b u ≠ 0) ∧ ∀ u ∈ B₀, Δ_b u ≠ 0 →
        ((M β u).filter (fun α ↦ (splitCoords c m).symm (α, u) ∈ Z)).card = C_b := by
    let N_b := (M β u₀).card; have hnz_le {u : Fin m → ℂ} (hu : u ∈ B₀) : nz_β β u ≤ N_b :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
        ((Multiset.card_map _ _).trans (hM_card β hu))
    let S_cards := (Finset.range (N_b + 1)).filter (fun k ↦ ∃ u' ∈ B₀, nz_β β u' = k)
    have hS_ne : S_cards.Nonempty := ⟨nz_β β u₀, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hnz_le hu₀B₀)), u₀, hu₀B₀, rfl⟩⟩
    let s_b := S_cards.max' hS_ne
    obtain ⟨_, u_star, hu_star, hnz_star⟩ := Finset.mem_filter.1 (Finset.max'_mem S_cards hS_ne)
    have hs_max {u : Fin m → ℂ} (hu : u ∈ B₀) : nz_β β u ≤ s_b := Finset.le_max' S_cards _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hnz_le hu)), u, hu, rfl⟩)
    have hesymm_star : (L_β β u_star).esymm s_b ≠ 0 := by
      have hcard : ((L_β β u_star).filter (fun x ↦ x ≠ 0)).card = s_b := hnz_star
      rw [esymm_eq_esymm_filter_ne_zero, ← hcard, Multiset.esymm, Multiset.powersetCard_self,
        Multiset.map_singleton, Multiset.sum_singleton]
      exact fun h0 ↦ (Multiset.mem_filter.1 (Multiset.prod_eq_zero_iff.1 h0)).2 rfl
    obtain ⟨z_b, hz_b⟩ : ∃ z_b : ℂ, ((L_β β u_star).esymm s_b).eval z_b ≠ 0 := by
      by_contra! hall; exact hesymm_star (Polynomial.funext fun z ↦ by simp [hall z])
    let Δ_b (u : Fin m → ℂ) : ℂ :=
      ((M β u).map fun α ↦ ∑ i : Fin (r_β β), f_β β i (α, u) * z_b ^ (i : ℕ)).esymm s_b
    have hΔ_eval (u : Fin m → ℂ) : Δ_b u = ((L_β β u).esymm s_b).eval z_b := by
      have hmap : (M β u).map (fun α ↦ ∑ i : Fin (r_β β), f_β β i (α, u) * z_b ^ (i : ℕ)) =
          (L_β β u).map (Polynomial.evalRingHom z_b) := by
        dsimp only [L_β, Q_β]; rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun α _ ↦ by simp [coe_evalRingHom, eval_finsetSum]
      simpa only [Δ_b, hmap, coe_evalRingHom] using esymm_map_ringHom (evalRingHom z_b) _ s_b
    have hΔ_an : AnalyticOnNhd ℂ Δ_b B₀ := fun u hu ↦
      analyticAt_esymm_map_piRoots_filter (fun _ ↦ hr) (fun q k ↦ ha_an q k u (hB₀_B hu))
        (hsphere_B₀ hu β) (fun α hα ↦ Finset.univ.analyticAt_fun_sum fun i _ ↦
          ((hf_β β i (α, u) ⟨(dist_pi_lt_iff (hε_β β)).2 fun q ↦
              (mem_closedBall.1 (hα q trivial)).trans_lt (hr_ε β),
            (hB₀_props hu).2.1 β⟩).comp_of_eq
            ((analyticAt_snd (𝕜 := ℂ)).prod (analyticAt_fst (𝕜 := ℂ))) rfl).mul analyticAt_const)
        s_b
    refine ⟨N_b - s_b, Δ_b, hΔ_an, ⟨u_star, hu_star, by rwa [hΔ_eval]⟩, fun u hu hΔu ↦ ?_⟩
    have hesymm_u : (L_β β u).esymm s_b ≠ 0 := fun h0 ↦ hΔu (by simp [hΔ_eval, h0])
    have hs_le_nz : s_b ≤ nz_β β u := not_lt.1 fun hlt ↦
      hesymm_u ((esymm_eq_esymm_filter_ne_zero _ _).trans (Multiset.esymm_of_card_lt hlt))
    have hflt_eq : ((M β u).filter (fun α ↦ (splitCoords c m).symm (α, u) ∈ Z)) =
        (M β u).filter (fun α ↦ Q_β β u α = 0) := Multiset.filter_congr fun α hα ↦ by
      have hα_ball : (α, u) ∈ ball β.1 (ε_β β) ×ˢ ball u₀ (ε_β β) :=
        ⟨(dist_pi_lt_iff (hε_β β)).2 fun q ↦
          (mem_ball.1 (Multiset.mem_filter.1 (mem_piRoots_iff.1 hα q)).2).trans (hr_ε β),
          (hB₀_props hu).2.1 β⟩
      have hiff := Set.ext_iff.1 (hZ_β β) (α, u)
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hα_ball, and_true] at hiff
      exact hiff.trans (hQ_zero β u α)
    have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· = (0 : ℂ[X])) (L_β β u))
    have hnz_eq : ((L_β β u).filter (fun x ↦ ¬ x = 0)).card = s_b :=
      le_antisymm (hs_max hu) hs_le_nz
    rw [Multiset.card_add, show ((L_β β u).filter (· = 0)).card =
        ((M β u).filter (fun α ↦ Q_β β u α = 0)).card by
      dsimp only [L_β]; rw [Multiset.filter_map, Multiset.card_map]; rfl,
      (Multiset.card_map _ _).trans (hM_card β hu), hnz_eq] at hsplit
    rw [hflt_eq]; omega
  choose C_β Δ_β hΔ_β_an hΔ_β_nz hΔ_β_const using hΔ_β_exists
  let Δ (u : Fin m → ℂ) : ℂ := (∏ q : Fin c, δ_sep q u) * (∏ β : S_tup, Δ_β β u)
  have hΔ_an : AnalyticOnNhd ℂ Δ B₀ :=
    (Finset.univ.analyticOnNhd_fun_prod fun q _ ↦ hδ_sep_an q).mul
      (Finset.univ.analyticOnNhd_fun_prod fun β _ ↦ hΔ_β_an β)
  have hΔ_nz : ∃ u ∈ B₀, Δ u ≠ 0 := by
    obtain ⟨u, huB₀, hprod⟩ := exists_ne_zero_finset_prod isOpen_ball hB₀_conn ⟨u₀, hu₀B₀⟩
      Finset.univ (f := Sum.elim δ_sep Δ_β) (fun x _ ↦ Sum.casesOn x hδ_sep_an hΔ_β_an)
      (fun x _ ↦ Sum.casesOn x hδ_sep_nz hΔ_β_nz)
    exact ⟨u, huB₀,
      by simpa only [Δ, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using hprod⟩
  let S_reg : Set (Fin (c + m) → ℂ) := {v ∈ Z | baseCoords c m v ∈ B₀ ∧ Δ (baseCoords c m v) ≠ 0}
  have hS_reg_ne : S_reg.Nonempty := by
    obtain ⟨u, huB₀, hΔu⟩ := hΔ_nz; obtain ⟨v, hvZ, hv_eq⟩ := hB₀_img huB₀
    exact ⟨v, hvZ, hv_eq ▸ huB₀, hv_eq ▸ hΔu⟩
  refine ⟨ρ, Δ, hρ, hB₀_B, hB₀_img, hΔ_an, hΔ_nz,
    isAnalyticSubmanifold_iff_exists_isOpen.2 ⟨hS_reg_ne, fun v₁ ⟨hv₁Z, hu₁B₀, hΔu₁⟩ ↦ ?_⟩⟩
  set u₁ := baseCoords c m v₁; set w₁ := fiberCoords c m v₁
  have hδ_u₁ (q : Fin c) : δ_sep q u₁ ≠ 0 :=
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hΔu₁)) q (Finset.mem_univ q)
  choose e_q _ μ_q W_q ψ_q hμ_q_pos hW_q_open hu₁_Wq _ hψ_q_an hψ_q_inj hP_q_fac using
    fun q : Fin c ↦ hδ_sep_loc q u₁ hu₁B₀ (hδ_u₁ q)
  have hP_fac (q : Fin c) {u : Fin m → ℂ} (hu : u ∈ W_q q) :
      P q u = ∏ j : Fin (e_q q), (X - C (ψ_q q j u)) ^ μ_q q j := hP_q_fac q u hu
  have hex_br (q : Fin c) {u : Fin m → ℂ} {w : ℂ} (hu : u ∈ W_q q) (h0 : (P q u).eval w = 0) :
      ∃ j : Fin (e_q q), w = ψ_q q j u := by
    rw [hP_fac q hu, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj0⟩ := h0; rw [eval_pow, eval_sub, eval_X, eval_C] at hj0
    exact ⟨j, sub_eq_zero.1 (eq_zero_of_pow_eq_zero hj0)⟩
  choose β₁_fn hβ₁T hw₁_ball using fun q : Fin c ↦
    (hB₀_props hu₁B₀).2.2 q (w₁ q) (ha_van q v₁ hv₁Z)
  let β₁ : S_tup := ⟨β₁_fn, Fintype.mem_piFinset.2 hβ₁T⟩
  choose j₁ hj₁_eq using fun q ↦ hex_br q (hu₁_Wq q) (ha_van q v₁ hv₁Z)
  let J_q (q : Fin c) := Finset.univ.filter fun j : Fin (e_q q) ↦ ψ_q q j u₁ ∈ ball (β₁.1 q) r
  let S_br := Fintype.piFinset J_q; let s₁ : S_br := ⟨j₁, Fintype.mem_piFinset.2 fun q ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hj₁_eq q]; exact hw₁_ball q⟩⟩
  let Ψ_br (s : ∀ q : Fin c, Fin (e_q q)) (u : Fin m → ℂ) : Fin c → ℂ := fun q ↦ ψ_q q (s q) u
  let μ_prod (s : ∀ q : Fin c, Fin (e_q q)) : ℕ := ∏ q : Fin c, μ_q q (s q)
  have hμ_prod_pos (s : ∀ q : Fin c, Fin (e_q q)) : 0 < μ_prod s :=
    Finset.prod_pos fun q _ ↦ hμ_q_pos q (s q)
  have hΨ_s₁_u₁ : Ψ_br s₁.1 u₁ = w₁ := funext fun q ↦ (hj₁_eq q).symm
  have hroot_ψ (q : Fin c) (j : Fin (e_q q)) : (P q u₁).eval (ψ_q q j u₁) = 0 := by
    rw [hP_fac q (hu₁_Wq q), eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [(hμ_q_pos q j).ne'])
  have hball_persist (q : Fin c) (j : Fin (e_q q)) :
      ∀ᶠ u in 𝓝 u₁, ψ_q q j u ∈ ball (β₁.1 q) r ↔ j ∈ J_q q := by
    have hcont := (hψ_q_an q j u₁ (hu₁_Wq q)).continuousAt; by_cases hj : j ∈ J_q q
    · filter_upwards [hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (Finset.mem_filter.1 hj).2)]
        with _ hu using iff_of_true hu hj
    · have hnot_cl : ψ_q q j u₁ ∈ (closedBall (β₁.1 q) r)ᶜ := fun hcl ↦
        (lt_or_eq_of_le (mem_closedBall.1 hcl)).elim
          (fun hb ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hb⟩))
          (fun hs ↦ hsphere_B₀ hu₁B₀ β₁ q _ hs (hroot_ψ q j))
      filter_upwards [hcont.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hnot_cl)]
        with _ hu using iff_of_false (fun hb ↦ hu (ball_subset_closedBall hb)) hj
  have hZ_avoid (s : S_br) (hnotZ : (splitCoords c m).symm (Ψ_br s.1 u₁, u₁) ∉ Z) :
      ∀ᶠ u in 𝓝 u₁, (splitCoords c m).symm (Ψ_br s.1 u, u) ∉ Z := by
    have hΩ : IsOpen (weierstrassCylinder c m B w₀ R \ Z) :=
      hZ.isComplexAnalyticSetIn.isOpen_sdiff (isOpen_weierstrassCylinder hZ.isOpen_base)
    have hcyl : (splitCoords c m).symm (Ψ_br s.1 u₁, u₁) ∈ weierstrassCylinder c m B w₀ R :=
      mem_weierstrassCylinder.2 ⟨by simp [hB₀_B hu₁B₀], fun q ↦ by
        simp only [fiberCoords_apply, splitCoords_symm_castAdd, Ψ_br]
        exact closedBall_subset_ball (half_lt_self (hZ.radius_pos q))
          (ha_root q u₁ (hB₀_B hu₁B₀) _ (hroot_ψ q (s.1 q)))⟩
    have hmap_cont : ContinuousAt (fun u ↦ (splitCoords c m).symm (Ψ_br s.1 u, u)) u₁ :=
      (splitCoords c m).symm.continuous.continuousAt.comp
        ((continuousAt_pi.2 fun q ↦ (hψ_q_an q (s.1 q) u₁ (hu₁_Wq q)).continuousAt).prodMk
          continuousAt_id)
    filter_upwards [hmap_cont.preimage_mem_nhds (hΩ.mem_nhds ⟨hcyl, hnotZ⟩)] with _ hu using hu.2
  obtain ⟨η, hη, hη_ball, hη_sep⟩ : ∃ η > 0, (∀ q : Fin c, dist (w₁ q) (β₁.1 q) + η < r) ∧
      ∀ s : S_br, s ≠ s₁ → 2 * η < dist (Ψ_br s.1 u₁) w₁ := by
    have hne_s {s : S_br} (hs : s ≠ s₁) : Ψ_br s.1 u₁ ≠ w₁ := fun heq ↦ hs <|
      Subtype.ext (funext fun q ↦ hψ_q_inj q u₁ (hu₁_Wq q) (congrFun (heq.trans hΨ_s₁_u₁.symm) q))
    exact (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <|
      (eventually_all.2 fun q ↦ (eventually_lt_nhds (sub_pos.2 (mem_ball.1 (hw₁_ball q)))).mono
        fun _ _ ↦ by linarith).and <| eventually_all.2 fun s ↦ eventually_imp_distrib_left.2
          fun hs ↦ (eventually_lt_nhds (half_pos (dist_pos.2 (hne_s hs)))).mono
            fun _ _ ↦ by linarith).exists (f := 𝓝[>] 0)
  obtain ⟨ρ₄, hρ₄, hW₄_props⟩ := Metric.mem_nhds_iff.1 <|
    (eventually_all.2 fun q ↦ (hW_q_open q).mem_nhds (hu₁_Wq q)).and <|
      Filter.Eventually.and (isOpen_ball.mem_nhds hu₁B₀) <|
        ((hΔ_an u₁ hu₁B₀).continuousAt.eventually_ne hΔu₁).and <|
          (eventually_all.2 fun q ↦ eventually_all.2 fun j ↦ hball_persist q j).and <|
            (eventually_all.2 fun s ↦ eventually_imp_distrib_left.2 (hZ_avoid s)).and <|
              eventually_all.2 fun s : S_br ↦ (continuousAt_pi.2 fun q ↦
                (hψ_q_an q (s.1 q) u₁ (hu₁_Wq q)).continuousAt).eventually
                  (ball_mem_nhds (Ψ_br s.1 u₁) hη)
  let W₄ := ball u₁ ρ₄; have hu₁W₄ : u₁ ∈ W₄ := mem_ball_self hρ₄
  have hsum_card {u : Fin m → ℂ} (hu : u ∈ W₄) :
      ∑ s : S_br, (if (splitCoords c m).symm (Ψ_br s.1 u, u) ∈ Z then μ_prod s.1 else 0) =
        C_β β₁ := by
    obtain ⟨huWq, huB₀, hΔu, hJ_iff, _, _⟩ := hW₄_props hu
    have hΨ_inj : Injective (fun s : S_br ↦ Ψ_br s.1 u) := fun s t hst ↦
      Subtype.ext (funext fun q ↦ hψ_q_inj q u (huWq q) (congrFun hst q))
    have hmem (α : Fin c → ℂ) (hα : α ∈ (M β₁ u).filter
        fun α ↦ (splitCoords c m).symm (α, u) ∈ Z) :
        α ∈ Finset.univ.image (fun s : S_br ↦ Ψ_br s.1 u) := by
      have hex_j (q : Fin c) : ∃ j ∈ J_q q, α q = ψ_q q j u := by
        obtain ⟨hm_r, hm_b⟩ :=
          Multiset.mem_filter.1 (mem_piRoots_iff.1 (Multiset.mem_of_mem_filter hα) q)
        obtain ⟨j, hαj⟩ := hex_br q (huWq q) ((mem_roots (monic_monicOfCoeff _).ne_zero).1 hm_r)
        exact ⟨j, (hJ_iff q j).1 (hαj ▸ hm_b), hαj⟩
      choose s_fn hsJ hαs using hex_j; exact Finset.mem_image.2
        ⟨⟨s_fn, Fintype.mem_piFinset.2 hsJ⟩, Finset.mem_univ _, (funext hαs).symm⟩
    rw [← hΔ_β_const β₁ u huB₀ ((Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hΔu)) β₁
      (Finset.mem_univ β₁)), ← Multiset.sum_count_eq_card hmem,
      Finset.sum_image fun _ _ _ _ h ↦ hΨ_inj h]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : (splitCoords c m).symm (Ψ_br s.1 u, u) ∈ Z
    · rw [ite_eq_left hs,
        Multiset.count_filter_of_pos (p := fun α ↦ (splitCoords c m).symm (α, u) ∈ Z) hs]
      dsimp only [M]; rw [count_piRoots]
      exact (Finset.prod_congr rfl fun q _ ↦ by
        rw [Multiset.count_filter_of_pos (p := (· ∈ ball (β₁.1 q) r))
            ((hJ_iff q (s.1 q)).2 (Fintype.mem_piFinset.1 s.2 q)),
          hP_fac q (huWq q), count_roots_prod_X_sub_C_pow]
        have hif (i : Fin (e_q q)) : (ψ_q q (s.1 q) u = ψ_q q i u) = (s.1 q = i) :=
          propext (hψ_q_inj q u (huWq q)).eq_iff
        simp [hif]).symm
    · rw [ite_eq_right hs,
        Multiset.count_filter_of_neg (p := fun α ↦ (splitCoords c m).symm (α, u) ∈ Z) hs]
  have hs₁_in_Z {u : Fin m → ℂ} (hu : u ∈ W₄) : (splitCoords c m).symm (Ψ_br s₁.1 u, u) ∈ Z := by
    have hsum_eq := (hsum_card hu).trans (hsum_card hu₁W₄).symm
    have hle_each (s : S_br) (_ : s ∈ Finset.univ) :
        (if (splitCoords c m).symm (Ψ_br s.1 u, u) ∈ Z then μ_prod s.1 else 0) ≤
          (if (splitCoords c m).symm (Ψ_br s.1 u₁, u₁) ∈ Z then μ_prod s.1 else 0) := by
      by_cases hsZ : (splitCoords c m).symm (Ψ_br s.1 u₁, u₁) ∈ Z
      · rw [ite_eq_left hsZ]; split_ifs <;> omega
      · rw [ite_eq_right hsZ, ite_eq_right ((hW₄_props hu).2.2.2.2.1 s hsZ)]
    have heq_s₁ := (Finset.sum_eq_sum_iff_of_le hle_each).1 hsum_eq s₁ (Finset.mem_univ s₁)
    have hs₁_u₁_Z : (splitCoords c m).symm (Ψ_br s₁.1 u₁, u₁) ∈ Z := by
      rw [hΨ_s₁_u₁, ← splitCoords_apply c m v₁, ContinuousLinearEquiv.symm_apply_apply]; exact hv₁Z
    rw [ite_eq_left hs₁_u₁_Z] at heq_s₁
    by_contra hnot; rw [ite_eq_right hnot] at heq_s₁; exact (hμ_prod_pos s₁.1).ne heq_s₁
  let O : Set (Fin (c + m) → ℂ) := {v | fiberCoords c m v ∈ ball w₁ η ∧ baseCoords c m v ∈ W₄}
  have hO_open : IsOpen O := (isOpen_ball.preimage (continuous_fiberCoords c m)).inter
    (isOpen_ball.preimage (continuous_baseCoords c m))
  have hgraph_eq : S_reg ∩ O = {v : Fin (c + m) → ℂ | (fun i ↦ v (Fin.natAdd c i)) ∈ W₄ ∧
      (fun j ↦ v (Fin.castAdd m j)) = Ψ_br s₁.1 fun i ↦ v (Fin.natAdd c i)} := by
    ext v; dsimp only [S_reg, O]; simp only [mem_inter_iff, mem_ofPred_eq]
    rw [show (fun j ↦ v (Fin.castAdd m j)) = fiberCoords c m v from
        funext fun j ↦ (fiberCoords_apply c m v j).symm,
      show (fun i ↦ v (Fin.natAdd c i)) = baseCoords c m v from
        funext fun i ↦ (baseCoords_apply c m v i).symm]
    refine ⟨fun ⟨⟨hvZ, _, _⟩, hvf, hvb⟩ ↦ ⟨hvb, ?_⟩, fun ⟨hvb, hvf⟩ ↦ ?_⟩
    · set u := baseCoords c m v; set w := fiberCoords c m v
      obtain ⟨huWq, _, _, hJ_iff, _, hΨ_close⟩ := hW₄_props hvb
      have hex_s (q : Fin c) : ∃ j ∈ J_q q, w q = ψ_q q j u := by
        obtain ⟨j, hwj⟩ := hex_br q (huWq q) (ha_van q v hvZ)
        have hw_r : w q ∈ ball (β₁.1 q) r := mem_ball.2 <|
          (dist_triangle (w q) (w₁ q) (β₁.1 q)).trans_lt <| by
            linarith [(dist_pi_lt_iff hη).1 (mem_ball.1 hvf) q, hη_ball q]
        exact ⟨j, (hJ_iff q j).1 (hwj ▸ hw_r), hwj⟩
      choose s_fn hsJ hws using hex_s; let s : S_br := ⟨s_fn, Fintype.mem_piFinset.2 hsJ⟩
      have hw_eq : w = Ψ_br s.1 u := funext hws; have hs_eq : s = s₁ := by
        by_contra hne; have h2 : dist (Ψ_br s.1 u) w₁ < η := hw_eq ▸ mem_ball.1 hvf
        linarith [hη_sep s hne, mem_ball.1 (hΨ_close s),
          dist_triangle_left (Ψ_br s.1 u₁) w₁ (Ψ_br s.1 u)]
      exact hw_eq.trans (congrArg (fun t : S_br ↦ Ψ_br t.1 u) hs_eq)
    · set u := baseCoords c m v; have hv_eq : v = (splitCoords c m).symm (Ψ_br s₁.1 u, u) := by
        rw [← hvf, ← splitCoords_apply c m v, ContinuousLinearEquiv.symm_apply_apply]
      obtain ⟨_, huB₀, hΔu, _, _, hΨ_close⟩ := hW₄_props hvb
      exact ⟨⟨hv_eq ▸ hs₁_in_Z hvb, huB₀, hΔu⟩, by rw [hvf, ← hΨ_s₁_u₁]; exact hΨ_close s₁, hvb⟩
  have hW₄_subm : IsAnalyticSubmanifold m W₄ := isOpen_ball.isAnalyticSubmanifold ⟨u₁, hu₁W₄⟩
  have hΨ_an_W₄ : AnalyticOnNhd ℂ (Ψ_br s₁.1) W₄ := fun u hu ↦
    AnalyticAt.pi fun q ↦ hψ_q_an q (s₁.1 q) u ((hW₄_props hu).1 q)
  exact ⟨O, hO_open, ⟨mem_ball_self hη, hu₁W₄⟩,
    hgraph_eq ▸ hW₄_subm.graph_pi (hΨ_an_W₄.analyticOnSubmanifold hW₄_subm)⟩

/-- Smooth-sheet points where `Δ (baseCoords c m v) ≠ 0` over `ball u₀ ρ` belong to the
`m`-dimensional regular locus `complexAnalyticRegLocus` of `Z` in the restricted Weierstrass
cylinder over `ball u₀ ρ`. -/
theorem IsWeierstrassBounded.subset_complexAnalyticRegLocus_of_smooth_sheet
    {c m N : ℕ} (e : (Fin (c + m) → ℂ) ≃L[ℂ] Fin N → ℂ) {Z : Set (Fin (c + m) → ℂ)}
    {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ} {u₀ : Fin m → ℂ} {ρ : ℝ}
    {Δ : (Fin m → ℂ) → ℂ} (hZ : IsWeierstrassBounded c m Z B w₀ R)
    (hΔ : AnalyticOnNhd ℂ Δ (Metric.ball u₀ ρ)) (hreg : TauCeti.IsAnalyticSubmanifold m
      {v ∈ Z | baseCoords c m v ∈ Metric.ball u₀ ρ ∧ Δ (baseCoords c m v) ≠ 0}) :
    {v ∈ Z | baseCoords c m v ∈ Metric.ball u₀ ρ ∧ Δ (baseCoords c m v) ≠ 0} ⊆
      complexAnalyticRegLocus e m (Z ∩ weierstrassCylinder c m (Metric.ball u₀ ρ) w₀ R)
        (weierstrassCylinder c m (Metric.ball u₀ ρ) w₀ R) := by
  intro v ⟨hvZ, hv_ball, hv_nz⟩; let Cyl₀ := weierstrassCylinder c m (ball u₀ ρ) w₀ R
  let W := {y ∈ Cyl₀ | Δ (baseCoords c m y) ≠ 0}
  have hW_open : IsOpen W := isOpen_iff_mem_nhds.2 fun y ⟨hy_cyl, hy_nz⟩ ↦
    inter_mem ((isOpen_weierstrassCylinder isOpen_ball).mem_nhds hy_cyl)
      (((hΔ _ (mem_weierstrassCylinder.1 hy_cyl).1).comp_of_eq (analyticAt_baseCoords c m y)
        rfl).continuousAt.eventually_ne hy_nz)
  have hv_cyl : v ∈ Cyl₀ := mem_weierstrassCylinder.2
    ⟨hv_ball, (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hvZ)).2⟩
  have hinter : (Z ∩ Cyl₀) ∩ W =
      {y ∈ Z | baseCoords c m y ∈ ball u₀ ρ ∧ Δ (baseCoords c m y) ≠ 0} := Set.ext fun y ↦
    ⟨fun ⟨⟨hyZ, hy_cyl⟩, _, hy_nz⟩ ↦ ⟨hyZ, (mem_weierstrassCylinder.1 hy_cyl).1, hy_nz⟩,
     fun ⟨hyZ, hy_b, hy_nz⟩ ↦
       have hy_c : y ∈ Cyl₀ := mem_weierstrassCylinder.2
         ⟨hy_b, (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hyZ)).2⟩
       ⟨⟨hyZ, hy_c⟩, hy_c, hy_nz⟩⟩
  refine mem_complexAnalyticRegLocus_iff.2 ⟨⟨hvZ, hv_cyl⟩, W, hW_open, ⟨hv_cyl, hv_nz⟩,
    fun _ hy ↦ hy.1, ?_⟩
  rwa [hinter, isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _),
    isMAnalyticSubmanifold_model_refl_iff]

/-! ### 3. Nonemptiness and density of the smooth locus under standard Lean axioms -/

private theorem mem_complexAnalyticRegLocus_image_equiv {n₁ n₂ N k : ℕ}
    (L : (Fin n₁ → ℂ) ≃L[ℂ] Fin n₂ → ℂ) (e : (Fin n₂ → ℂ) ≃L[ℂ] Fin N → ℂ)
    {Z U A : Set (Fin n₂ → ℂ)} {U' : Set (Fin n₁ → ℂ)} {y : Fin n₁ → ℂ} (hU_sub : L '' U' ⊆ U ∩ A)
    (hy : y ∈ complexAnalyticRegLocus (L.trans e) k (L ⁻¹' (Z ∩ A)) U') :
    L y ∈ complexAnalyticRegLocus e k Z U ∧ L y ∈ A := by
  obtain ⟨hyZA, W', hW'_open, hyW', hW'_sub, hsubm'⟩ := mem_complexAnalyticRegLocus_iff.1 hy
  let W := L '' W'; have hW_UA : W ⊆ U ∩ A := (image_mono hW'_sub).trans hU_sub
  have hZW : Z ∩ W = L '' ((L ⁻¹' (Z ∩ A)) ∩ W') := Set.ext fun v ↦
    ⟨fun ⟨hvZ, z, hzW', hz_eq⟩ ↦ ⟨z, ⟨by subst hz_eq; exact ⟨hvZ,
      (hW_UA (mem_image_of_mem L hzW')).2⟩, hzW'⟩, hz_eq⟩,
     fun ⟨z, ⟨hzZA, hzW'⟩, hvz⟩ ↦ hvz ▸ ⟨hzZA.1, mem_image_of_mem L hzW'⟩⟩
  refine ⟨mem_complexAnalyticRegLocus_iff.2 ⟨hyZA.1, W, L.toHomeomorph.isOpenMap W' hW'_open,
    mem_image_of_mem L hyW', fun _ hv ↦ (hW_UA hv).1, ?_⟩, hyZA.2⟩
  rw [isMAnalyticSubmanifold_model_iff, hZW, ← image_comp]
  change IsAnalyticSubmanifold k (⇑(L.trans e) '' _)
  rwa [isMAnalyticSubmanifold_model_iff] at hsubm'

/-- Every nonempty bounded Weierstrass analytic set `Z ⊆ weierstrassCylinder c m B w₀ R` has a
nonempty `k`-dimensional smooth locus for some `k ≤ m`. -/
theorem IsWeierstrassBounded.exists_nonempty_complexAnalyticRegLocus
    {c m N : ℕ} (e : (Fin (c + m) → ℂ) ≃L[ℂ] Fin N → ℂ)
    {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) (hne : Z.Nonempty) :
    ∃ k ≤ m, (complexAnalyticRegLocus e k Z (weierstrassCylinder c m B w₀ R)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne; by_cases hu₀_int : baseCoords c m x₀ ∈ interior (baseCoords c m '' Z)
  · obtain ⟨ρ, Δ, _, hB₀_B, _, hΔ_an, _, hreg⟩ :=
      hZ.exists_open_base_smooth_sheet_discriminant hu₀_int
    obtain ⟨v₁, hv₁⟩ := hreg.nonempty
    obtain ⟨_, W, hW_open, hv₁W, hW_sub, hsubm⟩ := mem_complexAnalyticRegLocus_iff.1
      (hZ.subset_complexAnalyticRegLocus_of_smooth_sheet e hΔ_an hreg hv₁)
    rw [inter_assoc, inter_eq_right.2 hW_sub] at hsubm
    exact ⟨m, le_rfl, v₁, mem_complexAnalyticRegLocus_iff.2 ⟨hv₁.1, W, hW_open, hv₁W,
      hW_sub.trans fun _ hy ↦ mem_weierstrassCylinder.2
        ⟨hB₀_B (mem_weierstrassCylinder.1 hy).1, (mem_weierstrassCylinder.1 hy).2⟩, hsubm⟩⟩
  · cases m with
    | zero =>
      have himg : baseCoords c 0 '' Z = univ :=
        eq_univ_of_forall fun u ↦ ⟨x₀, hx₀, Subsingleton.elim _ u⟩
      exact absurd (by simp [himg]) hu₀_int
    | succ m' =>
      obtain ⟨L_base, U₀, B', w₀', R', _, hu₀U₀, _, hcyl_eq, hZ'⟩ :=
        hZ.exists_step_of_notMem_interior (hZ.baseCoords_mem hx₀) hu₀_int
      let L := liftBaseEquiv c m' L_base
      have hx₀_pre : L.symm x₀ ∈ L ⁻¹' (Z ∩ {v | baseCoords c (m' + 1) v ∈ U₀}) := by
        change L (L.symm x₀) ∈ Z ∧ baseCoords c (m' + 1) (L (L.symm x₀)) ∈ U₀
        rw [L.apply_symm_apply]; exact ⟨hx₀, hu₀U₀⟩
      obtain ⟨k, hk, y₁, hy₁_reg⟩ :=
        hZ'.exists_nonempty_complexAnalyticRegLocus (L.trans e) ⟨L.symm x₀, hx₀_pre⟩
      exact ⟨k, hk.trans (Nat.le_succ m'), L y₁,
        (mem_complexAnalyticRegLocus_image_equiv L e (A := {v | baseCoords c (m' + 1) v ∈ U₀})
          (hcyl_eq ▸ Subset.rfl) hy₁_reg).1⟩
termination_by m

/-- Smooth-locus density for complex-analytic sets in `ℂ^N`: for every open set `U ⊆ Fin N → ℂ`
and every complex-analytic subset `Z` of `U`, the union of the `k`-dimensional regular loci
`complexAnalyticRegLocus e k Z U` (`0 ≤ k ≤ N`) is dense in `Z`. -/
theorem subset_closure_iUnion_complexAnalyticRegLocus
    {N n' : ℕ} (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hZ : IsComplexAnalyticSetIn Z U) :
    Z ⊆ closure (⋃ k : Fin (N + 1), complexAnalyticRegLocus e k Z U) := by
  let L₀ : (Fin (0 + N) → ℂ) ≃L[ℂ] (Fin N → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ proj (Fin.natAdd 0 i))
    (ContinuousLinearMap.pi fun j ↦ proj (Fin.cast (zero_add N) j))
    (fun _ ↦ funext fun _ ↦ by simp) (fun _ ↦ funext fun _ ↦ by simp)
  have hL₀_coe : (L₀ : (Fin (0 + N) → ℂ) → Fin N → ℂ) = baseCoords 0 N :=
    funext fun v ↦ funext fun i ↦ (baseCoords_apply 0 N v i).symm
  intro x₀ hx₀; rw [_root_.mem_closure_iff]; intro O hO hx₀O
  have hWB : IsWeierstrassBounded 0 N (baseCoords 0 N ⁻¹' (Z ∩ O)) (U ∩ O) Fin.elim0 Fin.elim0 :=
    isWeierstrassBounded_zero (hU.inter hO) (hZ.inter_open hO)
  obtain ⟨k, hk, v₁, hv₁_reg⟩ := hWB.exists_nonempty_complexAnalyticRegLocus (L₀.trans e)
    ⟨L₀.symm x₀, by simpa only [mem_preimage, ← hL₀_coe, L₀.apply_symm_apply] using ⟨hx₀, hx₀O⟩⟩
  have hsub : L₀ '' weierstrassCylinder 0 N (U ∩ O) Fin.elim0 Fin.elim0 ⊆ U ∩ O := by
    rintro _ ⟨v, hv, rfl⟩; simpa only [hL₀_coe] using (mem_weierstrassCylinder.1 hv).1
  obtain ⟨hy₁_reg, hy₁O⟩ := mem_complexAnalyticRegLocus_image_equiv L₀ e hsub
    (by simpa only [hL₀_coe] using hv₁_reg)
  exact ⟨L₀ v₁, hy₁O, mem_iUnion.2 ⟨⟨k, Nat.lt_succ_of_le hk⟩, hy₁_reg⟩⟩

end ComplexAnalytic
