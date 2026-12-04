module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TracialExpectation
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Order.Zorn

/-!
# Weakly Null Unitary Sequences in Diffuse Subalgebras

Every diffuse von Neumann subalgebra $Q \le L(G)$ admits a sequence of self-adjoint unitaries
$u_n \in Q$ whose images $u_n \delta_1$ form an orthonormal sequence in $\ell^2(G)$, and hence
converge weakly to $0$.

Construction:
1. Halve any nonzero projection in $Q$ repeatedly using diffuseness to find subprojections of
   arbitrarily small positive trace.
2. Apply Zorn's lemma to projection ranges to obtain subprojections of any prescribed trace
   $t \in [0, \tau(p)]$.
3. Build a dyadic tree of projections $P_n(w)$ ($w : \mathrm{Fin}\ n \to \mathrm{Bool}$) of trace
   $2^{-n}$ and set $u_n = \sum_v (-1)^{v_n} P_{n+1}(v)$ (Rademacher unitaries).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open TauCeti

namespace VonNeumannAlgebra

section DiffuseWeaklyNull

variable {G : Type*} [Group G]

private lemma proj_trace_eq_norm_sq {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) {p : Q} (hp : IsStarProjection p) :
    (groupTrace G ⟨p.1, hQM p.2⟩).re = ‖p.1 (groupDelta (1 : G))‖ ^ 2 := by
  have hp1 : IsStarProjection p.1 :=
    ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint⟩
  have hmul : star p.1 * p.1 = p.1 := by rw [hp1.isSelfAdjoint, hp1.isIdempotentElem.eq]
  rw [groupTrace_apply]
  have hinner : ⟪groupDelta (1 : G), p.1 (groupDelta (1 : G))⟫_ℂ =
      ⟪p.1 (groupDelta (1 : G)), p.1 (groupDelta (1 : G))⟫_ℂ := by
    calc ⟪groupDelta (1 : G), p.1 (groupDelta (1 : G))⟫_ℂ
        = ⟪groupDelta (1 : G), (star p.1 * p.1) (groupDelta (1 : G))⟫_ℂ := by rw [hmul]
      _ = ⟪p.1 (groupDelta (1 : G)), p.1 (groupDelta (1 : G))⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
  have hxx : ⟪p.1 (groupDelta (1 : G)), p.1 (groupDelta (1 : G))⟫_ℂ =
      ((‖p.1 (groupDelta (1 : G))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  change (⟪groupDelta (1 : G), p.1 (groupDelta (1 : G))⟫_ℂ).re = _
  rw [hinner, hxx, Complex.ofReal_re]

private lemma exists_subproj_le_eps {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQdiff : StarProjection.IsDiffuse Q)
    {p : Q} (hp : IsStarProjection p) (hne : p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Q, IsStarProjection r ∧ StarProjection.ProjLe r p ∧ r ≠ 0 ∧
      (groupTrace G ⟨r.1, hQM r.2⟩).re ≤ ε := by
  have hstep : ∀ q : Q, IsStarProjection q → StarProjection.ProjLe q p → q ≠ 0 →
      ∃ r : Q, IsStarProjection r ∧ StarProjection.ProjLe r p ∧ r ≠ 0 ∧
        (groupTrace G ⟨r.1, hQM r.2⟩).re ≤ (groupTrace G ⟨q.1, hQM q.2⟩).re / 2 := by
    intro q hq hqp hqne
    have hnotmin : ¬ StarProjection.IsMinimalProjection q := hQdiff q
    rw [StarProjection.isMinimalProjection_iff] at hnotmin
    push Not at hnotmin
    obtain ⟨s, hs, hsq, hs0, hsq_ne⟩ := hnotmin hqne hq
    have hsub_proj : IsStarProjection (q - s) := hsq.isStarProjection_sub hs hq
    have hsub_le : StarProjection.ProjLe (q - s) q := by
      rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, hsq.mul_eq]
    have hsub_ne : q - s ≠ 0 := fun h0 ↦ hsq_ne (sub_eq_zero.mp h0).symm
    have hsum : (groupTrace G ⟨s.1, hQM s.2⟩).re +
        (groupTrace G ⟨(q - s).1, hQM (q - s).2⟩).re =
        (groupTrace G ⟨q.1, hQM q.2⟩).re := by
      have h1 : (⟨q.1, hQM q.2⟩ : groupVonNeumannAlgebra G) =
          ⟨s.1, hQM s.2⟩ + ⟨(q - s).1, hQM (q - s).2⟩ := Subtype.ext (by simp)
      rw [h1, map_add, Complex.add_re]
    by_cases hle : (groupTrace G ⟨s.1, hQM s.2⟩).re ≤ (groupTrace G ⟨q.1, hQM q.2⟩).re / 2
    · exact ⟨s, hs, hsq.trans hqp, hs0, hle⟩
    · refine ⟨q - s, hsub_proj, hsub_le.trans hqp, hsub_ne, ?_⟩
      linarith
  have hind : ∀ n : ℕ, ∃ r : Q,
      IsStarProjection r ∧ StarProjection.ProjLe r p ∧ r ≠ 0 ∧
      (groupTrace G ⟨r.1, hQM r.2⟩).re ≤
        (groupTrace G ⟨p.1, hQM p.2⟩).re / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨p, hp, StarProjection.projLe_refl hp, hne, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq, hqp, hqne, hqtr⟩ := ih
      obtain ⟨r, hr, hrp, hrne, hrtr⟩ := hstep q hq hqp hqne
      refine ⟨r, hr, hrp, hrne, hrtr.trans ?_⟩
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hqtr (by norm_num)
  have h2m : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((groupTrace G ⟨p.1, hQM p.2⟩).re / ε)
  obtain ⟨r, hr, hrp, hrne, hrtr⟩ := hind n
  refine ⟨r, hr, hrp, hrne, hrtr.trans ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt : (groupTrace G ⟨p.1, hQM p.2⟩).re / ε < (2 : ℝ) ^ n := lt_of_lt_of_le hn (h2m n)
  rw [div_lt_iff₀ hε] at hlt
  rw [div_le_iff₀ hpos]
  linarith

private lemma projLe_iff_range_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {p q : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StarProjection.ProjLe p q ↔ (p.range : Set H) ⊆ (q.range : Set H) := by
  constructor
  · intro hpq
    rintro _ ⟨ξ, rfl⟩
    have hqp : q * p = p := by
      have := congrArg star hpq.mul_eq
      rwa [star_mul, hp.isSelfAdjoint, hq.isSelfAdjoint] at this
    refine ⟨p ξ, ?_⟩
    change q (p ξ) = p ξ
    rw [← mul_apply_eq_comp, hqp]
  · intro hsub
    rw [StarProjection.projLe_iff]
    have hqp : q * p = p := by
      ext1 ξ
      obtain ⟨η, hη⟩ := hsub ⟨ξ, rfl⟩
      change q η = p ξ at hη
      change q (p ξ) = p ξ
      rw [← hη, ← mul_apply_eq_comp, hq.isIdempotentElem.eq]
    have := congrArg star hqp
    rwa [star_mul, hp.isSelfAdjoint, hq.isSelfAdjoint] at this

private lemma starProjection_mem_of_chain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : VonNeumannAlgebra H} (c : Set (Set H))
    (hc : ∀ A ∈ c, ∃ q : Q, IsStarProjection q ∧ (q.1.range : Set H) = A)
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧
      (K : Set H) = closure (⋃₀ c) ∧
      ∀ (_ : CompleteSpace K), K.starProjection ∈ Q := by
  let U : Submodule ℂ H :=
    { carrier := ⋃₀ c
      zero_mem' := by
        obtain ⟨A, hA⟩ := hne
        obtain ⟨q, _, rfl⟩ := hc A hA
        exact ⟨(q.1.range : Set H), hA, q.1.range.zero_mem⟩
      add_mem' := by
        rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
        rcases hch.total hA hB with hAB | hBA
        · obtain ⟨q, _, rfl⟩ := hc B hB
          exact ⟨(q.1.range : Set H), hB, q.1.range.add_mem (hAB hx) hy⟩
        · obtain ⟨q, _, rfl⟩ := hc A hA
          exact ⟨(q.1.range : Set H), hA, q.1.range.add_mem hx (hBA hy)⟩
      smul_mem' := by
        rintro r x ⟨A, hA, hx⟩
        obtain ⟨q, _, rfl⟩ := hc A hA
        exact ⟨(q.1.range : Set H), hA, q.1.range.smul_mem r hx⟩ }
  let K : Submodule ℂ H := U.topologicalClosure
  refine ⟨K, Submodule.isClosed_topologicalClosure U, rfl, fun _ ↦ ?_⟩
  rw [← commutant_commutant Q, mem_commutant_iff]
  intro T hT
  have hK_inv : ∀ S ∈ Q.commutant, ∀ v ∈ K, S v ∈ K := fun S hS v hv ↦ by
    have hcl : IsClosed (S ⁻¹' (K : Set H)) :=
      (Submodule.isClosed_topologicalClosure U).preimage S.continuous
    have hsub : (U : Set H) ⊆ S ⁻¹' (K : Set H) := by
      rintro _ ⟨A, hA, hx⟩
      obtain ⟨q, _, rfl⟩ := hc A hA
      obtain ⟨ξ, rfl⟩ := hx
      change S (q.1 ξ) ∈ K
      have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hS q.1 q.2) ξ
      simp only [mul_apply_eq_comp] at hcomm
      rw [← hcomm]
      exact subset_closure ⟨(q.1.range : Set H), hA, ⟨S ξ, rfl⟩⟩
    exact closure_minimal hsub hcl hv
  symm
  ext1 v; apply ext_inner_left ℂ; intro w
  have hinv1 : K.starProjection (T (K.starProjection v)) = T (K.starProjection v) :=
    Submodule.starProjection_eq_self_iff.mpr
      (hK_inv T hT _ (Submodule.starProjection_apply_mem K v))
  have hinv2 : K.starProjection ((star T) (K.starProjection w)) =
      (star T) (K.starProjection w) :=
    Submodule.starProjection_eq_self_iff.mpr
      (hK_inv (star T) (star_mem hT) _ (Submodule.starProjection_apply_mem K w))
  calc ⟪w, (K.starProjection * T) v⟫_ℂ
      = ⟪K.starProjection w, T v⟫_ℂ := by
          rw [mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right]
    _ = ⟪(star T) (K.starProjection w), v⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪K.starProjection ((star T) (K.starProjection w)), v⟫_ℂ := by rw [hinv2]
    _ = ⟪(star T) (K.starProjection w), K.starProjection v⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right K _ _
    _ = ⟪K.starProjection w, T (K.starProjection v)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪w, K.starProjection (T (K.starProjection v))⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right K _ _
    _ = ⟪w, (T * K.starProjection) v⟫_ℂ := by rw [hinv1, mul_apply_eq_comp]

private lemma exists_subproj_exact_trace {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQdiff : StarProjection.IsDiffuse Q)
    {p : Q} (hp : IsStarProjection p) {t : ℝ} (ht0 : 0 ≤ t)
    (htp : t ≤ (groupTrace G ⟨p.1, hQM p.2⟩).re) :
    ∃ q : Q, IsStarProjection q ∧ StarProjection.ProjLe q p ∧
      (groupTrace G ⟨q.1, hQM q.2⟩).re = t := by
  let H := lp (fun _ : G ↦ ℂ) 2
  have hp1 : IsStarProjection p.1 :=
    ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint⟩
  let S_sub : Set (Set H) :=
    {A | ∃ q : Q, IsStarProjection q ∧ StarProjection.ProjLe q p ∧
      (groupTrace G ⟨q.1, hQM q.2⟩).re ≤ t ∧ (q.1.range : Set H) = A}
  have hchain : ∀ c ⊆ S_sub, IsChain (· ⊆ ·) c →
      ∃ ub ∈ S_sub, ∀ A ∈ c, A ⊆ ub := by
    intro c hcS hch
    by_cases hne : c.Nonempty
    · obtain ⟨K, hK_closed, hK_eq, hK_mem⟩ := starProjection_mem_of_chain c
        (fun A hA ↦ let ⟨q, hq, _, _, hqA⟩ := hcS hA; ⟨q, hq, hqA⟩) hch hne
      let hcomp : CompleteSpace K := hK_closed.completeSpace_coe
      let s : Q := ⟨K.starProjection, hK_mem hcomp⟩
      have hs_proj : IsStarProjection s :=
        ⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem.eq,
         Subtype.ext isStarProjection_starProjection.isSelfAdjoint⟩
      have hs_range : (s.1.range : Set H) = (K : Set H) := by
        ext v; constructor
        · rintro ⟨ξ, rfl⟩; exact Submodule.starProjection_apply_mem K ξ
        · intro hv; exact ⟨v, Submodule.starProjection_eq_self_iff.mpr hv⟩
      have hs_le_p : StarProjection.ProjLe s p := by
        rw [StarProjection.projLe_iff]; apply Subtype.ext
        change StarProjection.ProjLe s.1 p.1
        rw [projLe_iff_range_subset isStarProjection_starProjection hp1, hs_range, hK_eq]
        have hcl_p : IsClosed (p.1.range : Set H) :=
          ContinuousLinearMap.IsIdempotentElem.isClosed_range hp1.isIdempotentElem
        refine closure_minimal ?_ hcl_p
        rintro _ ⟨A, hA, hv⟩
        obtain ⟨q, hq, hqp, _, rfl⟩ := hcS hA
        have hq1 : IsStarProjection q.1 :=
          ⟨congrArg Subtype.val hq.isIdempotentElem.eq, congrArg Subtype.val hq.isSelfAdjoint⟩
        have hsub := (projLe_iff_range_subset hq1 hp1).mp (congrArg Subtype.val hqp.mul_eq)
        exact hsub hv
      have hs_tr : (groupTrace G ⟨s.1, hQM s.2⟩).re ≤ t := by
        rw [proj_trace_eq_norm_sq hQM hs_proj]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hmemK : s.1 (groupDelta (1 : G)) ∈ closure (⋃₀ c) := by
          rw [← hK_eq]; exact Submodule.starProjection_apply_mem K _
        obtain ⟨v, hvU, hdist⟩ :=
          Metric.mem_closure_iff.mp hmemK (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
        obtain ⟨A, hA, hvA⟩ := hvU
        obtain ⟨q, hq, _, hqtr, rfl⟩ := hcS hA
        have hq1 : IsStarProjection q.1 :=
          ⟨congrArg Subtype.val hq.isIdempotentElem.eq, congrArg Subtype.val hq.isSelfAdjoint⟩
        have hqs : StarProjection.ProjLe q.1 s.1 := by
          rw [projLe_iff_range_subset hq1 isStarProjection_starProjection, hs_range, hK_eq]
          exact fun w hw ↦ subset_closure ⟨(q.1.range : Set H), hA, hw⟩
        have hqs_eq : q.1 (s.1 (groupDelta (1 : G))) = q.1 (groupDelta (1 : G)) := by
          rw [← mul_apply_eq_comp, hqs.mul_eq]
        have hortho : ∀ w ∈ q.1.range,
            ⟪s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G)), w⟫_ℂ = 0 := by
          rintro _ ⟨η, rfl⟩
          calc ⟪s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G)), q.1 η⟫_ℂ
              = ⟪q.1.adjoint (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))), η⟫_ℂ :=
                  (ContinuousLinearMap.adjoint_inner_left q.1 η _).symm
            _ = ⟪q.1 (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))), η⟫_ℂ := by
                  rw [← ContinuousLinearMap.star_eq_adjoint q.1, hq1.isSelfAdjoint]
            _ = ⟪q.1 (s.1 (groupDelta (1 : G))) - q.1 (q.1 (groupDelta (1 : G))), η⟫_ℂ := by
                  rw [map_sub]
            _ = 0 := by
                  rw [hqs_eq, ← mul_apply_eq_comp, hq1.isIdempotentElem.eq, sub_self,
                    inner_zero_left]
        have hpyth1 : ‖s.1 (groupDelta (1 : G))‖ ^ 2 =
            ‖s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))‖ ^ 2 +
            ‖q.1 (groupDelta (1 : G))‖ ^ 2 := by
          have hadd : s.1 (groupDelta (1 : G)) =
              (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))) + q.1 (groupDelta (1 : G)) := by
            abel
          conv_lhs => rw [hadd]
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))) (q.1 (groupDelta (1 : G)))
            (hortho (q.1 (groupDelta (1 : G))) ⟨groupDelta (1 : G), rfl⟩)
        have hpyth2 : ‖s.1 (groupDelta (1 : G)) - v‖ ^ 2 =
            ‖s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))‖ ^ 2 +
            ‖q.1 (groupDelta (1 : G)) - v‖ ^ 2 := by
          have hadd : s.1 (groupDelta (1 : G)) - v =
              (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))) +
                (q.1 (groupDelta (1 : G)) - v) := by abel
          conv_lhs => rw [hadd]
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (s.1 (groupDelta (1 : G)) - q.1 (groupDelta (1 : G))) (q.1 (groupDelta (1 : G)) - v)
            (hortho (q.1 (groupDelta (1 : G)) - v)
              (q.1.range.sub_mem ⟨groupDelta (1 : G), rfl⟩ hvA))
        have hdist_sq : ‖s.1 (groupDelta (1 : G)) - v‖ ^ 2 ≤ ε := by
          rw [dist_eq_norm] at hdist
          have hsq : ‖s.1 (groupDelta (1 : G)) - v‖ ^ 2 ≤ (Real.sqrt ε) ^ 2 := by
            nlinarith [norm_nonneg (s.1 (groupDelta (1 : G)) - v), Real.sqrt_nonneg ε]
          rwa [Real.sq_sqrt hε.le] at hsq
        rw [proj_trace_eq_norm_sq hQM hq] at hqtr
        nlinarith [sq_nonneg ‖q.1 (groupDelta (1 : G)) - v‖]
      refine ⟨(s.1.range : Set H), ⟨s, hs_proj, hs_le_p, hs_tr, rfl⟩, fun A hA ↦ ?_⟩
      rw [hs_range, hK_eq]
      exact fun w hw ↦ subset_closure ⟨A, hA, hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨((0 : Q).1.range : Set H),
        ⟨0, IsStarProjection.zero Q, by rw [StarProjection.projLe_iff, zero_mul], ?_, rfl⟩,
        fun _ h ↦ h.elim⟩
      have h0 : (⟨(0 : Q).1, hQM (0 : Q).2⟩ : groupVonNeumannAlgebra G) = 0 := Subtype.ext rfl
      rw [h0, map_zero, Complex.zero_re]; exact ht0
  obtain ⟨A, ⟨q, hq, hqp, hqtr, rfl⟩, hmax⟩ := zorn_subset S_sub hchain
  refine ⟨q, hq, hqp, le_antisymm hqtr ?_⟩
  by_contra hlt
  push Not at hlt
  have hε : 0 < t - (groupTrace G ⟨q.1, hQM q.2⟩).re := sub_pos.mpr hlt
  have hsub_proj : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp
  have hsub_le : StarProjection.ProjLe (p - q) p := by
    rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hqp.mul_eq]
  have hsub_tr : (groupTrace G ⟨(p - q).1, hQM (p - q).2⟩).re =
      (groupTrace G ⟨p.1, hQM p.2⟩).re - (groupTrace G ⟨q.1, hQM q.2⟩).re := by
    have h1 : (⟨(p - q).1, hQM (p - q).2⟩ : groupVonNeumannAlgebra G) =
        ⟨p.1, hQM p.2⟩ - ⟨q.1, hQM q.2⟩ := Subtype.ext rfl
    rw [h1, map_sub, Complex.sub_re]
  have hsub_ne : p - q ≠ 0 := by
    intro h0
    have h0v : (p - q).1 = 0 := congrArg Subtype.val h0
    have h0M : (⟨(p - q).1, hQM (p - q).2⟩ : groupVonNeumannAlgebra G) = 0 := Subtype.ext h0v
    have : (groupTrace G ⟨(p - q).1, hQM (p - q).2⟩).re = 0 := by
      rw [h0M, map_zero, Complex.zero_re]
    linarith
  obtain ⟨r, hr, hr_le, hr_ne, hr_tr⟩ := exists_subproj_le_eps hQM hQdiff hsub_proj hsub_ne hε
  have hrq : r * q = 0 := by
    have h1 : (p - q) * q = 0 := by
      rw [sub_mul, (hqp.commute hq hp).symm, hqp.mul_eq, hq.isIdempotentElem.eq, sub_self]
    rw [← hr_le.mul_eq, mul_assoc, h1, mul_zero]
  have hqr : q * r = 0 := by
    have := congrArg star hrq
    rwa [star_mul, star_zero, hq.isSelfAdjoint, hr.isSelfAdjoint] at this
  have hqr_proj : IsStarProjection (q + r) := by
    refine ⟨?_, by rw [IsSelfAdjoint, star_add, hq.isSelfAdjoint, hr.isSelfAdjoint]⟩
    change (q + r) * (q + r) = q + r
    rw [mul_add, add_mul, add_mul, hq.isIdempotentElem.eq, hr.isIdempotentElem.eq,
      hqr, hrq, add_zero, zero_add]
  have hqr_le_p : StarProjection.ProjLe (q + r) p := by
    rw [StarProjection.projLe_iff, add_mul, hqp.mul_eq, (hr_le.trans hsub_le).mul_eq]
  have hq_le_qr : StarProjection.ProjLe q (q + r) := by
    rw [StarProjection.projLe_iff, mul_add, hq.isIdempotentElem.eq, hqr, add_zero]
  have hqr_tr : (groupTrace G ⟨(q + r).1, hQM (q + r).2⟩).re ≤ t := by
    have h1 : (⟨(q + r).1, hQM (q + r).2⟩ : groupVonNeumannAlgebra G) =
        ⟨q.1, hQM q.2⟩ + ⟨r.1, hQM r.2⟩ := Subtype.ext rfl
    rw [h1, map_add, Complex.add_re]; linarith
  have hq1 : IsStarProjection q.1 :=
    ⟨congrArg Subtype.val hq.isIdempotentElem.eq, congrArg Subtype.val hq.isSelfAdjoint⟩
  have hqr1 : IsStarProjection (q + r).1 :=
    ⟨congrArg Subtype.val hqr_proj.isIdempotentElem.eq,
     congrArg Subtype.val hqr_proj.isSelfAdjoint⟩
  have hsub_set : (q.1.range : Set H) ⊆ ((q + r).1.range : Set H) :=
    (projLe_iff_range_subset hq1 hqr1).mp (congrArg Subtype.val hq_le_qr.mul_eq)
  have hback := hmax ⟨q + r, hqr_proj, hqr_le_p, hqr_tr, rfl⟩ hsub_set
  have hle_back : StarProjection.ProjLe (q + r) q := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext
    exact (projLe_iff_range_subset hqr1 hq1).mpr hback
  have heq : q + r = q := hle_back.antisymm hqr_proj hq hq_le_qr
  exact hr_ne (add_left_cancel (heq.trans (add_zero q).symm))

private lemma exists_dyadic_proj_family {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQdiff : StarProjection.IsDiffuse Q) :
    ∃ P : ∀ n : ℕ, (Fin n → Bool) → Q,
      (∀ n w, IsStarProjection (P n w)) ∧
      (∀ n w₁ w₂, w₁ ≠ w₂ → P n w₁ * P n w₂ = 0) ∧
      (∀ n, ∑ w : Fin n → Bool, P n w = 1) ∧
      (∀ n w, (groupTrace G ⟨(P n w).1, hQM (P n w).2⟩).re = (1 / 2 : ℝ) ^ n) ∧
      (∀ n (w : Fin n → Bool),
        P n w = P (n + 1) (Fin.snoc w false) + P (n + 1) (Fin.snoc w true)) := by
  have hhalf : ∀ p : Q, IsStarProjection p →
      ∃ q : Q, IsStarProjection q ∧ StarProjection.ProjLe q p ∧
        (groupTrace G ⟨q.1, hQM q.2⟩).re = (groupTrace G ⟨p.1, hQM p.2⟩).re / 2 := by
    intro p hp
    have hnn : 0 ≤ (groupTrace G ⟨p.1, hQM p.2⟩).re := by
      rw [proj_trace_eq_norm_sq hQM hp]; positivity
    exact exists_subproj_exact_trace hQM hQdiff hp (by linarith) (by linarith)
  let split (p : Q) : Q :=
    let _ : Decidable (IsStarProjection p) := Classical.dec _
    if hp : IsStarProjection p then (hhalf p hp).choose else 0
  have hsplit_spec : ∀ p : Q, (hp : IsStarProjection p) →
      IsStarProjection (split p) ∧ StarProjection.ProjLe (split p) p ∧
        (groupTrace G ⟨(split p).1, hQM (split p).2⟩).re =
          (groupTrace G ⟨p.1, hQM p.2⟩).re / 2 := fun p hp ↦ by
    have h : split p = (hhalf p hp).choose := by
      dsimp only [split]
      split_ifs
      rfl
    rw [h]
    exact (hhalf p hp).choose_spec
  let P : ∀ n : ℕ, (Fin n → Bool) → Q := Nat.rec (fun _ ↦ 1) fun n prev v ↦
    if v (Fin.last n) = false then split (prev (Fin.init v))
    else prev (Fin.init v) - split (prev (Fin.init v))
  have hP_succ : ∀ n (v : Fin (n + 1) → Bool), P (n + 1) v =
      if v (Fin.last n) = false then split (P n (Fin.init v))
      else P n (Fin.init v) - split (P n (Fin.init v)) := fun _ _ ↦ rfl
  have hP_proj : ∀ n w, IsStarProjection (P n w) := by
    intro n
    induction n with
    | zero => intro _; exact IsStarProjection.one Q
    | succ k ih =>
      intro v
      rw [hP_succ]
      have hspec := hsplit_spec _ (ih (Fin.init v))
      split_ifs
      · exact hspec.1
      · exact hspec.2.1.isStarProjection_sub hspec.1 (ih (Fin.init v))
  have hP_snoc : ∀ n (w : Fin n → Bool),
      P n w = P (n + 1) (Fin.snoc w false) + P (n + 1) (Fin.snoc w true) := by
    intro n w
    rw [hP_succ, hP_succ]
    simp only [Fin.snoc_last, Fin.init_snoc, ↓reduceIte, Bool.true_eq_false]
    abel
  have hP_ortho : ∀ n w₁ w₂, w₁ ≠ w₂ → P n w₁ * P n w₂ = 0 := by
    intro n
    induction n with
    | zero =>
      intro w₁ w₂ hne; exact (hne (funext fun i ↦ Fin.elim0 i)).elim
    | succ k ih =>
      intro v₁ v₂ hne
      rw [hP_succ, hP_succ]
      have hsp₁ := hsplit_spec _ (hP_proj k (Fin.init v₁))
      have hsp₂ := hsplit_spec _ (hP_proj k (Fin.init v₂))
      by_cases hinit : Fin.init v₁ = Fin.init v₂
      · have hlast : v₁ (Fin.last k) ≠ v₂ (Fin.last k) := by
          intro hlast; apply hne; funext i
          refine Fin.lastCases hlast (fun j ↦ ?_) i
          exact congrFun hinit j
        rw [hinit]
        cases h1 : v₁ (Fin.last k) <;> cases h2 : v₂ (Fin.last k)
        · exact (hlast (h1.trans h2.symm)).elim
        · simp only [↓reduceIte, Bool.true_eq_false]
          rw [mul_sub, hsp₂.1.isIdempotentElem.eq, hsp₂.2.1.mul_eq, sub_self]
        · simp only [↓reduceIte, Bool.true_eq_false]
          rw [sub_mul, hsp₂.1.isIdempotentElem.eq,
            (hsp₂.2.1.commute hsp₂.1 (hP_proj k _)).symm, hsp₂.2.1.mul_eq, sub_self]
        · exact (hlast (h1.trans h2.symm)).elim
      · have h0 := ih _ _ hinit
        have hle₁ : ∀ b : Bool, (if b = false then split (P k (Fin.init v₁))
            else P k (Fin.init v₁) - split (P k (Fin.init v₁))) * P k (Fin.init v₁) =
            if b = false then split (P k (Fin.init v₁))
            else P k (Fin.init v₁) - split (P k (Fin.init v₁)) := fun b ↦ by
          split_ifs
          · exact hsp₁.2.1.mul_eq
          · rw [sub_mul, (hP_proj k _).isIdempotentElem.eq, hsp₁.2.1.mul_eq]
        have hle₂ : ∀ b : Bool, P k (Fin.init v₂) *
            (if b = false then split (P k (Fin.init v₂))
              else P k (Fin.init v₂) - split (P k (Fin.init v₂))) =
            if b = false then split (P k (Fin.init v₂))
            else P k (Fin.init v₂) - split (P k (Fin.init v₂)) := fun b ↦ by
          split_ifs
          · rw [(hsp₂.2.1.commute hsp₂.1 (hP_proj k _)).symm, hsp₂.2.1.mul_eq]
          · rw [mul_sub, (hP_proj k _).isIdempotentElem.eq,
              (hsp₂.2.1.commute hsp₂.1 (hP_proj k _)).symm, hsp₂.2.1.mul_eq]
        rw [← hle₁ (v₁ (Fin.last k)), ← hle₂ (v₂ (Fin.last k)), mul_assoc,
          ← mul_assoc (P k (Fin.init v₁)), h0, zero_mul, mul_zero]
  have hP_sum : ∀ n, ∑ w : Fin n → Bool, P n w = 1 := by
    intro n
    induction n with
    | zero => simp [P]
    | succ k ih =>
      let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun v ↦ (Fin.init v, v (Fin.last k))
          left_inv := fun ⟨w, b⟩ ↦ by simp
          right_inv := fun v ↦ Fin.snoc_init_self v }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hpair : ∀ w : Fin k → Bool,
          ∑ b : Bool, P (k + 1) (e (w, b)) = P k w := fun w ↦ by
        rw [Fintype.sum_bool, add_comm]
        exact (hP_snoc k w).symm
      simp_rw [hpair, ih]
  have hP_tr : ∀ n w, (groupTrace G ⟨(P n w).1, hQM (P n w).2⟩).re = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro _; change (groupTrace G 1).re = 1
      rw [(isTracialState_groupTrace G).map_one, Complex.one_re]
    | succ k ih =>
      intro v
      rw [hP_succ]
      have hsp := hsplit_spec _ (hP_proj k (Fin.init v))
      have ihv := ih (Fin.init v)
      split_ifs
      · rw [hsp.2.2, ihv, pow_succ]; ring
      · have hsub : (⟨(P k (Fin.init v) - split (P k (Fin.init v))).1,
            hQM (P k (Fin.init v) - split (P k (Fin.init v))).2⟩ : groupVonNeumannAlgebra G) =
            ⟨(P k (Fin.init v)).1, hQM (P k (Fin.init v)).2⟩ -
            ⟨(split (P k (Fin.init v))).1, hQM (split (P k (Fin.init v))).2⟩ := Subtype.ext rfl
        rw [hsub, map_sub, Complex.sub_re, hsp.2.2, ihv, pow_succ]; ring
  exact ⟨P, hP_proj, hP_ortho, hP_sum, hP_tr, hP_snoc⟩

private lemma dyadic_proj_refine {R : Type*} [AddCommMonoid R]
    (P : ∀ n : ℕ, (Fin n → Bool) → R)
    (hP_snoc : ∀ n (w : Fin n → Bool),
      P n w = P (n + 1) (Fin.snoc w false) + P (n + 1) (Fin.snoc w true))
    {m k : ℕ} (w : Fin m → Bool) :
    P m w = ∑ v ∈ Finset.univ.filter
      (fun v : Fin (m + k) → Bool ↦ (fun i : Fin m ↦ v (Fin.castAdd k i)) = w),
      P (m + k) v := by
  induction k with
  | zero =>
    have hfilt : Finset.univ.filter
        (fun v : Fin (m + 0) → Bool ↦ (fun i : Fin m ↦ v (Fin.castAdd 0 i)) = w) = {w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h i,
        fun h ↦ by subst h; funext i; simp⟩
    rw [hfilt, Finset.sum_singleton]; rfl
  | succ k ih =>
    rw [ih]
    have hstep : ∀ v : Fin (m + k) → Bool,
        P (m + k) v = P (m + k + 1) (Fin.snoc v false) + P (m + k + 1) (Fin.snoc v true) :=
      fun v ↦ hP_snoc (m + k) v
    simp_rw [hstep]
    let S₀ := Finset.univ.filter
      (fun v : Fin (m + k) → Bool ↦ (fun i : Fin m ↦ v (Fin.castAdd k i)) = w)
    have heq_sum : ∑ v ∈ S₀, (P (m + k + 1) (Fin.snoc v false) +
          P (m + k + 1) (Fin.snoc v true)) =
        ∑ p ∈ S₀ ×ˢ (Finset.univ : Finset Bool), P (m + k + 1) (Fin.snoc p.1 p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
    rw [heq_sum]
    refine Finset.sum_nbij (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨v, b⟩ hp
      rw [Finset.mem_product] at hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      have hc : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by ext; simp
      rw [hc, Fin.snoc_castSucc]
      exact congrFun hp.1.2 i
    · intro ⟨v₁, b₁⟩ _ ⟨v₂, b₂⟩ _ h
      ext
      · exact congrFun (by simpa using congrArg Fin.init h) _
      · simpa using congrArg (fun f ↦ f (Fin.last (m + k))) h
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      refine ⟨(Fin.init v, v (Fin.last (m + k))), ?_, Fin.snoc_init_self v⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, Finset.mem_univ _⟩
      change v (Fin.castAdd k i).castSucc = w i
      have hc : (Fin.castAdd k i).castSucc = Fin.castAdd (k + 1) i := by ext; simp
      rw [hc]; exact congrFun hv.2 i
    · intro _ _; rfl

private lemma rademacher_mul_eq {R : Type*} [Ring R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (P : ∀ n : ℕ, (Fin n → Bool) → R)
    (hP_idem : ∀ n w, P n w * P n w = P n w)
    (hP_ortho : ∀ n w₁ w₂, w₁ ≠ w₂ → P n w₁ * P n w₂ = 0)
    (hP_snoc : ∀ n (w : Fin n → Bool),
      P n w = P (n + 1) (Fin.snoc w false) + P (n + 1) (Fin.snoc w true))
    (m k : ℕ) :
    let sgn (b : Bool) : ℂ := if b = false then 1 else -1
    let u (n : ℕ) : R := ∑ v : Fin (n + 1) → Bool, sgn (v (Fin.last n)) • P (n + 1) v
    u m * u (m + 1 + k) =
      ∑ v : Fin (m + 1 + (k + 1)) → Bool,
        (sgn (v (Fin.castAdd (k + 1) (Fin.last m))) *
          sgn (v (Fin.last (m + 1 + k)))) • P (m + 1 + (k + 1)) v := by
  intro sgn u
  have hm_eq : u m = ∑ v : Fin (m + 1 + (k + 1)) → Bool,
      sgn (v (Fin.castAdd (k + 1) (Fin.last m))) • P (m + 1 + (k + 1)) v := by
    change ∑ w : Fin (m + 1) → Bool, sgn (w (Fin.last m)) • P (m + 1) w = _
    have h1 : ∀ w : Fin (m + 1) → Bool, sgn (w (Fin.last m)) • P (m + 1) w =
        ∑ v ∈ Finset.univ.filter
          (fun v : Fin (m + 1 + (k + 1)) → Bool ↦
            (fun i : Fin (m + 1) ↦ v (Fin.castAdd (k + 1) i)) = w),
          sgn (v (Fin.castAdd (k + 1) (Fin.last m))) • P (m + 1 + (k + 1)) v := fun w ↦ by
      rw [dyadic_proj_refine P hP_snoc (k := k + 1) w, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      rw [congrFun hv.2 (Fin.last m)]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hm_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  change (sgn (v₁ (Fin.castAdd (k + 1) (Fin.last m))) • P (m + 1 + (k + 1)) v₁) *
      (∑ v₂ : Fin (m + 1 + (k + 1)) → Bool,
        sgn (v₂ (Fin.last (m + 1 + k))) • P (m + 1 + (k + 1)) v₂) = _
  rw [Finset.mul_sum, Finset.sum_eq_single v₁]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hP_idem _ v₁]
  · intro v₂ _ hv
    rw [smul_mul_assoc, mul_smul_comm, hP_ortho _ v₁ v₂ hv.symm, smul_zero, smul_zero]
  · intro h; exact (h (Finset.mem_univ v₁)).elim

private lemma rademacher_sign_sum_eq_zero (m k : ℕ) :
    let sgn (b : Bool) : ℂ := if b = false then 1 else -1
    ∑ v : Fin (m + 1 + (k + 1)) → Bool,
      sgn (v (Fin.castAdd (k + 1) (Fin.last m))) * sgn (v (Fin.last (m + 1 + k))) = 0 := by
  intro sgn
  let e : (Fin (m + 1 + k) → Bool) × Bool ≃ (Fin (m + 1 + (k + 1)) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun v ↦ (Fin.init v, v (Fin.last (m + 1 + k)))
      left_inv := fun ⟨w, b⟩ ↦ by simp
      right_inv := fun v ↦ Fin.snoc_init_self v }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [Fintype.sum_bool]
  have hidx : Fin.castAdd (k + 1) (Fin.last m) = (Fin.castAdd k (Fin.last m)).castSucc := by
    ext; simp
  have h1 : Fin.snoc (α := fun _ ↦ Bool) w true (Fin.castAdd (k + 1) (Fin.last m)) =
      w (Fin.castAdd k (Fin.last m)) := by
    rw [hidx]; simp
  have h2 : Fin.snoc (α := fun _ ↦ Bool) w false (Fin.castAdd (k + 1) (Fin.last m)) =
      w (Fin.castAdd k (Fin.last m)) := by
    rw [hidx]; simp
  have h3 : Fin.snoc (α := fun _ ↦ Bool) w true (Fin.last (m + 1 + k)) = true := by simp
  have h4 : Fin.snoc (α := fun _ ↦ Bool) w false (Fin.last (m + 1 + k)) = false := by simp
  change sgn (Fin.snoc (α := fun _ ↦ Bool) w true (Fin.castAdd (k + 1) (Fin.last m))) *
      sgn (Fin.snoc (α := fun _ ↦ Bool) w true (Fin.last (m + 1 + k))) +
    sgn (Fin.snoc (α := fun _ ↦ Bool) w false (Fin.castAdd (k + 1) (Fin.last m))) *
      sgn (Fin.snoc (α := fun _ ↦ Bool) w false (Fin.last (m + 1 + k))) = 0
  rw [h1, h2, h3, h4]
  simp [sgn]

private lemma proj_trace_eq_ofReal {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) {p : Q} (hp : IsStarProjection p) :
    groupTrace G ⟨p.1, hQM p.2⟩ = ((groupTrace G ⟨p.1, hQM p.2⟩).re : ℂ) := by
  have hp1 : IsStarProjection p.1 :=
    ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint⟩
  have hmul : star p.1 * p.1 = p.1 := by rw [hp1.isSelfAdjoint, hp1.isIdempotentElem.eq]
  rw [proj_trace_eq_norm_sq hQM hp, groupTrace_apply]
  calc ⟪groupDelta (1 : G), p.1 (groupDelta (1 : G))⟫_ℂ
      = ⟪groupDelta (1 : G), (star p.1 * p.1) (groupDelta (1 : G))⟫_ℂ := by rw [hmul]
    _ = ⟪p.1 (groupDelta (1 : G)), p.1 (groupDelta (1 : G))⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
    _ = ((‖p.1 (groupDelta (1 : G))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl

private lemma rademacher_trace_eq_zero {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G)
    (P : ∀ n : ℕ, (Fin n → Bool) → Q)
    (hP_proj : ∀ n w, IsStarProjection (P n w))
    (hP_ortho : ∀ n w₁ w₂, w₁ ≠ w₂ → P n w₁ * P n w₂ = 0)
    (hP_tr : ∀ n w, (groupTrace G ⟨(P n w).1, hQM (P n w).2⟩).re = (1 / 2 : ℝ) ^ n)
    (hP_snoc : ∀ n (w : Fin n → Bool),
      P n w = P (n + 1) (Fin.snoc w false) + P (n + 1) (Fin.snoc w true))
    (m k : ℕ) :
    let sgn (b : Bool) : ℂ := if b = false then 1 else -1
    let u (n : ℕ) : Q := ∑ v : Fin (n + 1) → Bool, sgn (v (Fin.last n)) • P (n + 1) v
    groupTrace G ⟨(u m * u (m + 1 + k)).1, hQM (u m * u (m + 1 + k)).2⟩ = 0 := by
  intro sgn u
  have hprod := rademacher_mul_eq P (fun n w ↦ (hP_proj n w).isIdempotentElem.eq)
    hP_ortho hP_snoc m k
  let incl : Q →ₗ[ℂ] groupVonNeumannAlgebra G :=
    { toFun := fun a ↦ ⟨a.1, hQM a.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hprod_tr : groupTrace G (incl (u m * u (m + 1 + k))) =
      ∑ v : Fin (m + 1 + (k + 1)) → Bool,
        (sgn (v (Fin.castAdd (k + 1) (Fin.last m))) *
          sgn (v (Fin.last (m + 1 + k)))) *
          groupTrace G ⟨(P (m + 1 + (k + 1)) v).1, hQM (P (m + 1 + (k + 1)) v).2⟩ := by
    rw [hprod, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul]; rfl
  change groupTrace G (incl (u m * u (m + 1 + k))) = 0
  rw [hprod_tr]
  have htr_const : ∀ v : Fin (m + 1 + (k + 1)) → Bool,
      groupTrace G ⟨(P (m + 1 + (k + 1)) v).1, hQM (P (m + 1 + (k + 1)) v).2⟩ =
        (((1 / 2 : ℝ) ^ (m + 1 + (k + 1)) : ℝ) : ℂ) := fun v ↦ by
    rw [proj_trace_eq_ofReal hQM (hP_proj _ v), hP_tr]
  simp_rw [htr_const, ← Finset.sum_mul]
  rw [rademacher_sign_sum_eq_zero m k, zero_mul]

/-- **Orthonormal self-adjoint unitary sequence from diffuseness:** every diffuse von Neumann
subalgebra $Q \le L(G)$ admits a sequence of self-adjoint unitaries $u_n \in Q$ whose images
$u_n \delta_1$ form an orthonormal sequence in $\ell^2(G)$. -/
theorem exists_orthonormal_unitary_seq_of_isDiffuse
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQdiff : StarProjection.IsDiffuse Q) :
    ∃ u : ℕ → Q,
      (∀ n, star (u n) = u n ∧ u n * u n = 1) ∧
      Orthonormal ℂ (fun n ↦ (u n).1 (groupDelta (1 : G))) := by
  obtain ⟨P, hP_proj, hP_ortho, hP_sum, hP_tr, hP_snoc⟩ :=
    exists_dyadic_proj_family hQM hQdiff
  let sgn (b : Bool) : ℂ := if b = false then 1 else -1
  let u (n : ℕ) : Q :=
    ∑ v : Fin (n + 1) → Bool, sgn (v (Fin.last n)) • P (n + 1) v
  have hu_sa : ∀ n, star (u n) = u n := fun n ↦ by
    simp only [u, star_sum, star_smul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [(hP_proj (n + 1) v).isSelfAdjoint]
    congr 1; cases v (Fin.last n) <;> simp [sgn]
  have hu_sq : ∀ n, u n * u n = 1 := fun n ↦ by
    change (∑ v₁ : Fin (n + 1) → Bool, sgn (v₁ (Fin.last n)) • P (n + 1) v₁) * u n = 1
    rw [Finset.sum_mul]
    calc ∑ v₁ : Fin (n + 1) → Bool, (sgn (v₁ (Fin.last n)) • P (n + 1) v₁) * u n
        = ∑ v₁ : Fin (n + 1) → Bool, P (n + 1) v₁ := by
          refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
          change (sgn (v₁ (Fin.last n)) • P (n + 1) v₁) *
              (∑ v₂ : Fin (n + 1) → Bool, sgn (v₂ (Fin.last n)) • P (n + 1) v₂) = _
          rw [Finset.mul_sum, Finset.sum_eq_single v₁]
          · rw [smul_mul_assoc, mul_smul_comm, smul_smul, (hP_proj _ v₁).isIdempotentElem.eq]
            cases v₁ (Fin.last n) <;> simp [sgn]
          · intro v₂ _ hv
            rw [smul_mul_assoc, mul_smul_comm, hP_ortho _ v₁ v₂ hv.symm, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ v₁)).elim
      _ = 1 := hP_sum (n + 1)
  have hinner_lt : ∀ m n : ℕ, m < n →
      ⟪(u m).1 (groupDelta (1 : G)), (u n).1 (groupDelta (1 : G))⟫_ℂ = 0 := by
    intro m n hmn
    have htr_inner : ⟪(u m).1 (groupDelta (1 : G)), (u n).1 (groupDelta (1 : G))⟫_ℂ =
        groupTrace G ⟨(u m * u n).1, hQM (u m * u n).2⟩ := by
      have hsa1 : star (u m).1 = (u m).1 := congrArg Subtype.val (hu_sa m)
      rw [groupTrace_apply]
      calc ⟪(u m).1 (groupDelta (1 : G)), (u n).1 (groupDelta (1 : G))⟫_ℂ
          = ⟪(star (u m).1) (groupDelta (1 : G)), (u n).1 (groupDelta (1 : G))⟫_ℂ := by
              rw [hsa1]
        _ = ⟪groupDelta (1 : G), ((u m).1 * (u n).1) (groupDelta (1 : G))⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
    rw [htr_inner]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hlast : m + k + 1 = m + 1 + k := by omega
    rw [hlast]
    exact rademacher_trace_eq_zero hQM P hP_proj hP_ortho hP_tr hP_snoc m k
  have hortho : Orthonormal ℂ (fun n ↦ (u n).1 (groupDelta (1 : G))) := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hsa1 : star (u m).1 = (u m).1 := congrArg Subtype.val (hu_sa m)
      have hsq1 : (u m).1 * (u m).1 = 1 := congrArg Subtype.val (hu_sq m)
      calc ⟪(u m).1 (groupDelta (1 : G)), (u m).1 (groupDelta (1 : G))⟫_ℂ
          = ⟪groupDelta (1 : G), (u m).1.adjoint ((u m).1 (groupDelta (1 : G)))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right (u m).1 _ _).symm
        _ = ⟪groupDelta (1 : G), ((u m).1 * (u m).1) (groupDelta (1 : G))⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint (u m).1, hsa1, mul_apply_eq_comp]
        _ = ⟪groupDelta (1 : G), groupDelta (1 : G)⟫_ℂ := by
              rw [hsq1, one_apply_eq_self]
        _ = groupTrace G 1 := by
              rw [groupTrace_apply]; rfl
        _ = 1 := (isTracialState_groupTrace G).map_one
    · simp only [hmn, ↓reduceIte]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hinner_lt m n hlt
      · rw [← inner_conj_symm, hinner_lt n m hgt, map_zero]
  exact ⟨u, fun n ↦ ⟨hu_sa n, hu_sq n⟩, hortho⟩

/-- **Weakly null unitary sequence from diffuseness:** every diffuse von Neumann subalgebra
$Q \le L(G)$ admits a sequence of self-adjoint unitaries $u_n \in Q$ whose images $u_n \delta_1$
form an orthonormal sequence in $\ell^2(G)$ and hence converge weakly to $0$. -/
theorem exists_weaklyNull_unitary_seq_of_isDiffuse
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQdiff : StarProjection.IsDiffuse Q) :
    ∃ u : ℕ → Q,
      (∀ n, star (u n) = u n ∧ u n * u n = 1) ∧
      ∀ ξ : lp (fun _ : G ↦ ℂ) 2,
        Filter.Tendsto (fun n ↦ ⟪ξ, (u n).1 (groupDelta (1 : G))⟫_ℂ)
          Filter.atTop (nhds 0) := by
  obtain ⟨u, hu, hortho⟩ := exists_orthonormal_unitary_seq_of_isDiffuse hQM hQdiff
  refine ⟨u, hu, fun ξ ↦ ?_⟩
  have hsum := hortho.inner_products_summable (x := ξ)
  have htend : Filter.Tendsto (fun n ↦ ‖⟪(u n).1 (groupDelta (1 : G)), ξ⟫_ℂ‖ ^ 2)
      Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [dist_zero_right]
  have hnorm_symm : ‖⟪ξ, (u n).1 (groupDelta (1 : G))⟫_ℂ‖ =
      ‖⟪(u n).1 (groupDelta (1 : G)), ξ⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hnorm_symm]
  nlinarith [norm_nonneg ⟪(u n).1 (groupDelta (1 : G)), ξ⟫_ℂ]

end DiffuseWeaklyNull

end VonNeumannAlgebra
