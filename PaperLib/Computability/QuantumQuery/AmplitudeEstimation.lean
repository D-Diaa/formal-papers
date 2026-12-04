module

public import PaperLib.Computability.QuantumQuery.ControlledGrover

/-!
# Brassard–Høyer–Mosca–Tapp Quantum Amplitude Estimation

This module constructs Brassard–Høyer–Mosca–Tapp (2000) quantum amplitude estimation as a
single-measurement `QuantumQuery.QuantumAlgorithm` in Heinrich's quantum query model, and derives
sharp upper bounds on `meanSum` for `[0, 1]`-valued, nonnegative bounded, and symmetric bounded
functions.

## Main declarations

- `QuantumQuery.qftInvPrefixUnitary`: embedding of the inverse $M$-point Quantum Fourier Transform
  into `EuclideanSpace ℂ (Fin (2 ^ t))` on the prefix `j < M`.
- `QuantumQuery.bhmt_circuit_exists`: exact $(4M - 2)$-query BHMT amplitude-estimation circuit
  realizing the Dirichlet-kernel measurement probabilities on `Fin M`.
- `QuantumQuery.amplitudeEstimation_unitInterval`: BHMT theorem for $[0, 1]$-valued functions with
  error $2\pi \sqrt{S_\iota(f)} / M + \pi^2 / M^2 + 2^{-m^*}$ and probability $\ge 8 / \pi^2$.
- `QuantumQuery.amplitudeEstimation_nonneg_bounded`: scaled BHMT bound for $0 \le f \le B$.
- `QuantumQuery.minQueryErrorStd_meanSum_bounded_le`: $262 B / n$ quantum summation upper bound on
  $\{f : \iota \to \mathbb{R} \mid \forall x, |f(x)| \le B\}$ for all $n \ge 1$.
- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_top_le`: specialization to the discrete
  $L_\infty$ unit ball `discreteLpBall ⊤`.
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Inverse-QFT Prefix Unitary and Exact BHMT Circuit -/

section BhmtCircuit

/-- Embed `(qftUnitary hM).symm` into `EuclideanSpace ℂ (Fin (2 ^ t))` on the prefix `j < M`. -/
noncomputable def qftInvPrefixUnitary {M t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t) :
    EuclideanSpace ℂ (Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ t)) where
  toFun v := WithLp.toLp 2 fun j ↦
    if hj : j.val < M then
      ((qftUnitary hM).symm (WithLp.toLp 2 fun r : Fin M ↦
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j.val, hj⟩
    else v.ofLp j
  invFun v := WithLp.toLp 2 fun j ↦
    if hj : j.val < M then
      (qftUnitary hM (WithLp.toLp 2 fun r : Fin M ↦
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j.val, hj⟩
    else v.ofLp j
  map_add' v w := by
    ext j
    simp only [PiLp.add_apply]
    by_cases hj : j.val < M <;> simp only [hj, ↓reduceDIte]
    change ((qftUnitary hM).symm ((WithLp.toLp 2 fun r : Fin M ↦
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩) +
        (WithLp.toLp 2 fun r : Fin M ↦ w.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩))).ofLp
        ⟨j.val, hj⟩ = _
    rw [map_add, PiLp.add_apply]
  map_smul' c v := by
    ext j
    simp only [PiLp.smul_apply, RingHom.id_apply]
    by_cases hj : j.val < M <;> simp only [hj, ↓reduceDIte]
    change ((qftUnitary hM).symm (c • (WithLp.toLp 2 fun r : Fin M ↦
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩))).ofLp ⟨j.val, hj⟩ = _
    rw [map_smul, PiLp.smul_apply]
  left_inv v := by
    ext j; rw [WithLp.ofLp_toLp]
    by_cases hj : j.val < M
    · simp only [hj, ↓reduceDIte]
      have hsub : (WithLp.toLp 2 fun r : Fin M ↦
          (WithLp.toLp 2 fun j' : Fin (2 ^ t) ↦
            if h : j'.val < M then ((qftUnitary hM).symm (WithLp.toLp 2 fun r' : Fin M ↦
              v.ofLp ⟨r'.val, lt_of_lt_of_le r'.isLt hMt⟩)).ofLp ⟨j'.val, h⟩
            else v.ofLp j').ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩) =
          (qftUnitary hM).symm (WithLp.toLp 2 fun r' : Fin M ↦
            v.ofLp ⟨r'.val, lt_of_lt_of_le r'.isLt hMt⟩) := by
        ext r; simp [r.isLt]
      rw [hsub, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    · simp only [hj, ↓reduceDIte]
  right_inv v := by
    ext j; rw [WithLp.ofLp_toLp]
    by_cases hj : j.val < M
    · simp only [hj, ↓reduceDIte]
      have hsub : (WithLp.toLp 2 fun r : Fin M ↦
          (WithLp.toLp 2 fun j' : Fin (2 ^ t) ↦
            if h : j'.val < M then (qftUnitary hM (WithLp.toLp 2 fun r' : Fin M ↦
              v.ofLp ⟨r'.val, lt_of_lt_of_le r'.isLt hMt⟩)).ofLp ⟨j'.val, h⟩
            else v.ofLp j').ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩) =
          qftUnitary hM (WithLp.toLp 2 fun r' : Fin M ↦
            v.ofLp ⟨r'.val, lt_of_lt_of_le r'.isLt hMt⟩) := by
        ext r; simp [r.isLt]
      rw [hsub, LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp]
    · simp only [hj, ↓reduceDIte]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ t) ↦ j.val < M),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ t) ↦ j.val < M)]
    congr 1
    · have hbij : ∀ g : Fin (2 ^ t) → ℝ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ t) ↦ j.val < M), g j =
            ∑ r : Fin M, g ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩ := fun g ↦ by
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin M ↦ x.val) h))
          (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hMt⟩, by simp [r.isLt], Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, hbij]
      let u : EuclideanSpace ℂ (Fin M) :=
        WithLp.toLp 2 fun r : Fin M ↦ v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩
      have hnorm :
          ∑ x : Fin M, ‖((qftUnitary hM).symm u).ofLp x‖ ^ 2 = ∑ x : Fin M, ‖u.ofLp x‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hnorm
      rw [WithLp.ofLp_toLp]; simp [r.isLt, u]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot : ¬ j.val < M := (Finset.mem_filter.mp hj).2
      rw [WithLp.ofLp_toLp]; simp [hnot]

theorem qftInvPrefixUnitary_def {M t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t)
    (v : EuclideanSpace ℂ (Fin (2 ^ t))) :
    qftInvPrefixUnitary hM hMt v = WithLp.toLp 2 fun j ↦
      if hj : j.val < M then
        ((qftUnitary hM).symm (WithLp.toLp 2 fun r : Fin M ↦
          v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j.val, hj⟩
      else v.ofLp j :=
  rfl

@[simp]
theorem qftInvPrefixUnitary_apply {M t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t)
    (v : EuclideanSpace ℂ (Fin (2 ^ t))) (j : Fin (2 ^ t)) :
    (qftInvPrefixUnitary hM hMt v).ofLp j =
      if hj : j.val < M then
        ((qftUnitary hM).symm (WithLp.toLp 2 fun r : Fin M ↦
          v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j.val, hj⟩
      else v.ofLp j := by
  rw [qftInvPrefixUnitary_def, WithLp.ofLp_toLp]

@[simp]
theorem qftInvPrefixUnitary_symm_apply {M t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t)
    (v : EuclideanSpace ℂ (Fin (2 ^ t))) (j : Fin (2 ^ t)) :
    ((qftInvPrefixUnitary hM hMt).symm v).ofLp j =
      if hj : j.val < M then
        (qftUnitary hM (WithLp.toLp 2 fun r : Fin M ↦
          v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j.val, hj⟩
      else v.ofLp j := by
  change (WithLp.toLp 2 fun j' : Fin (2 ^ t) ↦
    if hj' : j'.val < M then
      (qftUnitary hM (WithLp.toLp 2 fun r : Fin M ↦
        v.ofLp ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩)).ofLp ⟨j'.val, hj'⟩
    else v.ofLp j').ofLp j = _
  rw [WithLp.ofLp_toLp]

/-- Exact BHMT circuit construction: given any finite nonempty `ι`, `m_star`-bit encoding `β`,
weights `w : Fin (2 ^ m_star) → [0, 1]`, and `M ≥ 1`, there is a single-measurement
`QuantumAlgorithm ι R (Fin M)` using `4 * M - 2` queries whose output distribution on `y : Fin M`
is the exact symmetrized QPE Dirichlet kernel at angle `θ = arcsin (√(meanSum (w ∘ β ∘ f)))`. -/
theorem bhmt_circuit_exists {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (w : Fin (2 ^ m_star) → ℝ)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (A : QuantumAlgorithm ι R (Fin M)),
      A.numQueries = 4 * M - 2 ∧
      ∀ (f : ι → R),
        let a_tilde : ℝ := meanSum (fun x : ι ↦ w (β (f x)))
        let θ : ℝ := Real.arcsin (Real.sqrt a_tilde)
        ∀ y : Fin M,
          A.prob f {y} =
            (1 / 2) * ((M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
              Complex.exp (Complex.I * (2 * (j.val : ℝ) * θ)) *
                star (qftPhase M y.val j.val)‖ ^ 2 +
              (M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
                Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ)) *
                  star (qftPhase M y.val j.val)‖ ^ 2) := by
  classical
  let N := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let k := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  let t := Nat.clog 2 M
  have hM_le : M ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) M
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let Q := bhmtQuery (ι := ι) m_star t β
  have hQm : Q.m = k + 1 + m_star + (1 + t) := bhmtQuery_m m_star t β
  let eFull : (((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t)) ≃ Fin (2 ^ Q.m) :=
    (bhmtWorkCtrlEquiv k m_star t).trans (finCongr (by rw [hQm]))
  let W := (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2
  let zeroW : W := ((0, 0), 0, 0)
  let SχW : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := phaseFlip (fun p : W ↦ p.2.2 = 1)
  let Ψ : EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eFull
  rcases bhmtWorkEvolution (ι := ι) (R := R) m_star t β
      (fun _ x ↦ Real.arcsin (Real.sqrt (w x))) hM hM_le with ⟨prodSeq0, hevol⟩
  let qftInvExt := qftInvPrefixUnitary hM hM_le
  let eSwap : (Fin (2 ^ t) × W) ≃ (W × Fin (2 ^ t)) := Equiv.prodComm _ _
  let ΦSwap : EuclideanSpace ℂ (Fin (2 ^ t) × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eSwap
  let ctrlRegOp (C : EuclideanSpace ℂ (Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ t))) :
      EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t)) :=
    (ΦSwap.symm.trans (tensorRight C)).trans ΦSwap
  let prodSeq : Fin (4 * M - 2 + 1) →
      (EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t))) := fun r ↦
    if r.val = 4 * M - 2 then (prodSeq0 r).trans (ctrlRegOp qftInvExt) else prodSeq0 r
  let alg : QuantumAlgorithm ι R (Fin M) :=
    { query := Q
      numQueries := 4 * M - 2
      unitaries := fun r ↦ (Ψ.symm.trans (prodSeq r)).trans Ψ
      initState := eFull (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
      output := fun s ↦
        let j := (eFull.symm s).2
        if hj : j.val < M then ⟨j.val, hj⟩ else ⟨0, hM⟩ }
  refine ⟨alg, rfl, fun f ↦ ?_⟩
  rcases hevol f with ⟨a0, ha0_norm, ha0_coord, hmid_slice⟩
  let Qw := bhmtWorkQuery m_star β f
  let Gf : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := SχW.trans (reflectUnitVec a0 ha0_norm)
  let stateMid := evalBlockSeq (tensorRight Qw) (4 * M - 2) prodSeq0
    (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1)
  have heFull_eq : eFull = bhmtWorkCtrlEquiv k m_star t := by
    ext p; rfl
  have hfinal_eq : alg.finalState f = Ψ (ctrlRegOp qftInvExt stateMid) := by
    rw [alg.finalState_def, alg.evalOp_def, evalOpAux_eq_evalBlockSeq]
    have hconj : (Ψ.trans (Q.unitary f)).trans Ψ.symm = tensorRight Qw := by
      dsimp only [Ψ]
      rw [heFull_eq]
      exact bhmtQuery_unitary_conj (ι := ι) m_star t β f
    rw [evalBlockSeq_conj Ψ (tensorRight Qw) (Q.unitary f) hconj]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 1
    have hinit : Ψ.symm (EuclideanSpace.single alg.initState (1 : ℂ)) =
        EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1 := by
      apply Ψ.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      dsimp only [Ψ, alg]
      rw [EuclideanSpace.piLpCongrLeft_single]
    rw [hinit]
    have hlast : ∀ (n : ℕ) (B Uend : EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (W × Fin (2 ^ t))) (Us : Fin (n + 1) → _),
        evalBlockSeq B n (fun r ↦ if r.val = n then (Us r).trans Uend else Us r) =
          (evalBlockSeq B n Us).trans Uend := by
      intro n B Uend Us; cases n with
      | zero => ext v p; simp [evalBlockSeq_zero]
      | succ m =>
        rw [evalBlockSeq_succ, evalBlockSeq_succ]
        have hlt : (fun j : Fin (m + 1) ↦
            if j.castSucc.val = m + 1 then (Us j.castSucc).trans Uend else Us j.castSucc) =
            (fun j : Fin (m + 1) ↦ Us j.castSucc) := by
          funext j
          have hj_ne : j.castSucc.val ≠ m + 1 := by
            rw [Fin.val_castSucc]; exact ne_of_lt j.isLt
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
        rw [hlt]; ext v p; simp [LinearIsometryEquiv.trans_apply]
    dsimp only [prodSeq]
    rw [hlast (4 * M - 2) (tensorRight Qw) (ctrlRegOp qftInvExt) prodSeq0]; rfl
  intro a_tilde θ y
  let yExt : Fin (2 ^ t) := ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩
  let sliceY : EuclideanSpace ℂ W :=
    ((M : ℝ)⁻¹ : ℂ) • ∑ j : Fin M, star (qftPhase M y.val j.val) • (Gf ^ j.val) a0
  have hprob_eq_norm_sq : alg.prob f {y} = ‖sliceY‖ ^ 2 := by
    rw [alg.prob_def, hfinal_eq, EuclideanSpace.norm_sq_eq]
    have hbij :
        ∑ s ∈ Finset.univ.filter (fun s : Fin (2 ^ alg.query.m) ↦
            alg.output s ∈ ({y} : Set (Fin M))),
          ‖(Ψ (ctrlRegOp qftInvExt stateMid)).ofLp s‖ ^ 2 =
        ∑ p ∈ Finset.univ.filter (fun p : W × Fin (2 ^ t) ↦ alg.output (eFull p) = y),
          ‖(ctrlRegOp qftInvExt stateMid).ofLp p‖ ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      have heq_sum := (Equiv.sum_comp eFull (fun s : Fin (2 ^ Q.m) ↦
        if alg.output s ∈ ({y} : Set (Fin M)) then
          ‖(Ψ (ctrlRegOp qftInvExt stateMid)).ofLp s‖ ^ 2 else 0)).symm
      change (∑ s : Fin (2 ^ Q.m), if alg.output s ∈ ({y} : Set (Fin M)) then
          ‖(Ψ (ctrlRegOp qftInvExt stateMid)).ofLp s‖ ^ 2 else 0) = _
      rw [heq_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hΨp : (Ψ (ctrlRegOp qftInvExt stateMid)).ofLp (eFull p) =
          (ctrlRegOp qftInvExt stateMid).ofLp p := by
        dsimp only [Ψ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.symm_apply_apply]
      simp [hΨp]
    rw [hbij]
    have hqft_coord : ∀ (w' : W) (j : Fin (2 ^ t)),
        (ctrlRegOp qftInvExt stateMid).ofLp (w', j) =
          if hj : j.val < M then
            ((M : ℝ)⁻¹ : ℂ) * ∑ r : Fin M, star (qftPhase M j.val r.val) *
              ((Gf ^ r.val) a0).ofLp w'
          else 0 := by
      intro w' j
      dsimp only [ctrlRegOp]; rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      have hΦ1 : (ΦSwap (tensorRight qftInvExt (ΦSwap.symm stateMid))).ofLp (w', j) =
          (qftInvExt (WithLp.toLp 2 (fun j' : Fin (2 ^ t) ↦
            (ΦSwap.symm stateMid).ofLp (j', w')))).ofLp j := by
        have hstep1 : (ΦSwap (tensorRight qftInvExt (ΦSwap.symm stateMid))).ofLp (w', j) =
            (tensorRight qftInvExt (ΦSwap.symm stateMid)).ofLp (j, w') := by
          dsimp only [ΦSwap]
          rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
          rfl
        rw [hstep1]
        have htr := congrArg (fun u : EuclideanSpace ℂ (Fin (2 ^ t)) ↦ u.ofLp j)
          (tensorRight_slice qftInvExt (ΦSwap.symm stateMid) w')
        simpa using htr
      rw [hΦ1]
      have hsl : ∀ j0 : Fin (2 ^ t),
          (WithLp.toLp 2 (fun j' : Fin (2 ^ t) ↦ (ΦSwap.symm stateMid).ofLp (j', w'))).ofLp j0 =
            if j0.val < M then
              (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((Gf ^ j0.val) a0).ofLp w' else 0 := by
        intro j0
        have h1 : (ΦSwap.symm stateMid).ofLp (j0, w') = stateMid.ofLp (w', j0) := by
          dsimp only [ΦSwap]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
            LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
        have h2 := congrArg (fun u : EuclideanSpace ℂ W ↦ u.ofLp w') (hmid_slice j0)
        rw [WithLp.ofLp_toLp, h1]; rw [WithLp.ofLp_toLp] at h2
        change stateMid.ofLp (w', j0) =
          (if j0.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • (Gf ^ j0.val) a0 else 0).ofLp w' at h2
        rw [h2]
        by_cases hj0 : j0.val < M <;> simp [hj0]
      dsimp only [qftInvExt]
      rw [qftInvPrefixUnitary_apply]
      by_cases hj : j.val < M
      · simp only [hj, ↓reduceDIte, qftUnitary_symm_apply]
        have hscale :
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) = ((M : ℝ)⁻¹ : ℂ) := by
          have hreal : (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹ = (M : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hM_posR)]
          exact_mod_cast hreal
        calc _ = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ r : Fin M,
              star (qftPhase M j.val r.val) *
                ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((Gf ^ r.val) a0).ofLp w') := by
              congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [WithLp.ofLp_toLp, hsl ⟨r.val, lt_of_lt_of_le r.isLt hM_le⟩]
              simp [r.isLt]
          _ = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                ∑ r : Fin M, star (qftPhase M j.val r.val) * ((Gf ^ r.val) a0).ofLp w' := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ((M : ℝ)⁻¹ : ℂ) * ∑ r : Fin M,
                star (qftPhase M j.val r.val) * ((Gf ^ r.val) a0).ofLp w' := by rw [hscale]
      · simp only [hj, ↓reduceDIte]
        have hslj := hsl j
        rw [WithLp.ofLp_toLp, ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hslj
        exact hslj
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have hout : ∀ j : Fin (2 ^ t), alg.output (eFull (w', j)) =
        if hj : j.val < M then ⟨j.val, hj⟩ else ⟨0, hM⟩ := fun j ↦ by
      dsimp only [alg]; rw [Equiv.symm_apply_apply]
    have hsum_j : (∑ j : Fin (2 ^ t),
          if alg.output (eFull (w', j)) = y then ‖(ctrlRegOp qftInvExt stateMid).ofLp (w', j)‖ ^ 2
          else 0) =
        ‖(ctrlRegOp qftInvExt stateMid).ofLp (w', yExt)‖ ^ 2 := by
      rw [Finset.sum_eq_single yExt]
      · simp [hout, yExt, y.isLt]
      · intro j _ hne
        by_cases hj : j.val < M
        · have hne_out : alg.output (eFull (w', j)) ≠ y := by
            rw [hout]; simp only [hj, ↓reduceDIte]
            intro heq; exact hne (Fin.ext (congrArg (fun x : Fin M ↦ x.val) heq))
          simp [hne_out]
        · rw [hqft_coord w' j]; simp [hj]
      · intro habs; exact absurd (Finset.mem_univ yExt) habs
    rw [hsum_j, hqft_coord w' yExt]
    simp only [yExt, y.isLt, ↓reduceDIte]
    congr 2; dsimp only [sliceY]; simp only [PiLp.smul_apply, smul_eq_mul]; congr 1
    have hsum_ofLp : ∀ (s : Finset (Fin M)) (g : Fin M → EuclideanSpace ℂ W),
        (∑ r ∈ s, g r).ofLp w' = ∑ r ∈ s, (g r).ofLp w' := fun s g ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hsum_ofLp]; exact Finset.sum_congr rfl fun r _ ↦ by simp
  rw [hprob_eq_norm_sq]
  let v0 : EuclideanSpace ℂ W := WithLp.toLp 2 (fun p : W ↦ if p.2.2 = 0 then a0.ofLp p else 0)
  let v1 : EuclideanSpace ℂ W := WithLp.toLp 2 (fun p : W ↦ if p.2.2 = 1 then a0.ofLp p else 0)
  have ha0_split : a0 = v0 + v1 := by ext ⟨idx, x, a⟩; fin_cases a <;> simp [v0, v1]
  have hv0_orth : inner ℂ v0 v1 = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun ⟨idx, x, a⟩ _ ↦ ?_
    fin_cases a <;> simp [v0, v1]
  have hv0_Sχ : SχW v0 = v0 := by ext ⟨idx, x, a⟩; fin_cases a <;> simp [SχW, v0]
  have hv1_Sχ : SχW v1 = -v1 := by ext ⟨idx, x, a⟩; fin_cases a <;> simp [SχW, v1]
  have ha_tilde_mem : 0 ≤ a_tilde ∧ a_tilde ≤ 1 := by
    dsimp only [a_tilde]; rw [meanSum_def]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (hw _).1), ?_⟩
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, w (β (f x))
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ (hw _).2) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (ne_of_gt hNR_pos)]
  have hv1_norm_sq : ‖v1‖ ^ 2 = a_tilde := by
    rw [EuclideanSpace.norm_sq_eq]; dsimp only [a_tilde]; rw [meanSum_def]
    have hsum : ∑ p : W, ‖v1.ofLp p‖ ^ 2 =
        ∑ r : Fin N, (N : ℝ)⁻¹ * w (β (f ((Fintype.equivFin ι).symm r))) := by
      let emb : Fin N → W := fun r ↦ ((⟨r.val, lt_of_lt_of_le r.isLt hN_le⟩, 0), 0, 1)
      have hinj : Function.Injective emb :=
        fun r₁ r₂ h ↦ Fin.ext (congrArg (fun p : W ↦ p.1.1.val) h)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [v1, emb]; rw [WithLp.ofLp_toLp]; simp only [↓reduceIte]; rw [ha0_coord]
        have hcond : (0 : Fin 2) = 0 ∧ r.val < Fintype.card ι ∧ (0 : Fin (2 ^ m_star)) = 0 :=
          ⟨rfl, r.isLt, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        simp only [one_ne_zero, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
        change (Real.sqrt (N : ℝ) ^ 2)⁻¹ *
            (Real.sin (Real.arcsin (Real.sqrt (w (β (f ((Fintype.equivFin ι).symm r))))))) ^ 2 = _
        rw [Real.sq_sqrt (le_of_lt hNR_pos), Real.sin_arcsin
          (by linarith [Real.sqrt_nonneg (w (β (f ((Fintype.equivFin ι).symm r))))])
          (Real.sqrt_le_one.mpr (hw _).2), Real.sq_sqrt (hw _).1]
      · intro ⟨⟨i, fl⟩, x, a⟩ _ hnot
        dsimp only [v1]; rw [WithLp.ofLp_toLp]
        by_cases ha : a = 1
        · subst ha; simp only [↓reduceIte]; rw [ha0_coord]
          by_cases hcond : fl = 0 ∧ i.val < Fintype.card ι ∧ x = 0
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨⟨i.val, hcond.2.1⟩, Finset.mem_univ _, ?_⟩
            rcases hcond with ⟨rfl, _, rfl⟩; rfl
          · rw [dite_eq_right_of_eq_false (eq_false hcond)]; simp
        · simp [ha]
    rw [hsum, ← Finset.mul_sum]; congr 1
    exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun x : ι ↦ w (β (f x)))
  exact grover_qpe_slice_norm_sq a0 v0 v1 ha0_norm ha0_split hv0_orth SχW hv0_Sχ hv1_Sχ
    ha_tilde_mem.1 ha_tilde_mem.2 hv1_norm_sq hM y

end BhmtCircuit

/-! ### Brassard–Høyer–Mosca–Tapp Amplitude Estimation Theorems -/

section AmplitudeEstimationTheorems

/-- Brassard–Høyer–Mosca–Tapp (2000) quantum amplitude estimation in Heinrich's quantum query model:
for any finite nonempty `ι`, query parameter `M ≥ 1`, and precision `m_star : ℕ`, there exists a
single-measurement quantum algorithm `A` using `4 * M - 2` queries such that for every
`f : ι → [0, 1]`, `A` estimates `meanSum f` within
`2π √(meanSum f) / M + π² / M² + 2^{-m_star}` with probability at least `8 / π²` (hence `≥ 3/4`). -/
theorem amplitudeEstimation_unitInterval {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : ℕ) (hM : 1 ≤ M) (m_star : ℕ) :
    ∃ (A : QuantumAlgorithm ι ℝ ℝ),
      A.numQueries = 4 * M - 2 ∧
      ∀ (f : ι → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        8 / Real.pi ^ 2 ≤ A.prob f (Metric.closedBall (meanSum f)
          (2 * Real.pi * Real.sqrt (meanSum f) / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
            (2 : ℝ) ^ (-(m_star : ℝ)))) := by
  classical
  rcases bhmt_circuit_exists (ι := ι) m_star (unitIntervalBeta m_star) (unitIntervalGamma m_star)
      (fun y ↦ unitIntervalGamma_mem y) M hM with ⟨A₀, hnum, hprob⟩
  let ψ : Fin M → ℝ := fun y ↦ Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2
  refine ⟨A₀.mapOutput ψ, hnum, fun f hf ↦ ?_⟩
  rw [A₀.prob_postcomp]
  let a_tilde : ℝ := meanSum (fun x : ι ↦ unitIntervalGamma m_star (unitIntervalBeta m_star (f x)))
  let θ : ℝ := Real.arcsin (Real.sqrt a_tilde)
  have ha_tilde_mem : 0 ≤ a_tilde ∧ a_tilde ≤ 1 := by
    dsimp only [a_tilde]; rw [meanSum_def]
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ (unitIntervalGamma_mem _).1), ?_⟩
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, unitIntervalGamma m_star (unitIntervalBeta m_star (f x))
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ (unitIntervalGamma_mem _).2)
            (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (ne_of_gt hN)]
  have ha_tilde_le : a_tilde ≤ meanSum f := by
    dsimp only [a_tilde]; rw [meanSum_def, meanSum_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ unitIntervalGamma_beta_le m_star (hf x).1 (hf x).2)
      (by positivity)
  have hdisc_err : |meanSum f - a_tilde| ≤ (2 : ℝ) ^ (-(m_star : ℝ)) := by
    dsimp only [a_tilde]; rw [meanSum_def, meanSum_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    calc (Fintype.card ι : ℝ)⁻¹ *
            |∑ x : ι, (f x - unitIntervalGamma m_star (unitIntervalBeta m_star (f x)))|
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            ∑ x : ι, |f x - unitIntervalGamma m_star (unitIntervalBeta m_star (f x))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (2 : ℝ) ^ (-(m_star : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦
              abs_sub_unitIntervalGamma_beta_le m_star (hf x).1 (hf x).2)
            (by positivity)
      _ = (2 : ℝ) ^ (-(m_star : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hN), one_mul]
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a_tilde)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ = Real.sqrt a_tilde :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a_tilde]) (Real.sqrt_le_one.mpr ha_tilde_mem.2)
  have hsinθ_sq : Real.sin θ ^ 2 = a_tilde := by rw [hsinθ, Real.sq_sqrt ha_tilde_mem.1]
  have hqpe := bhmt_qpe_prob_ge hM hθ0 hθpi
  let G : Finset (Fin M) := Finset.univ.filter fun y : Fin M ↦
    |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2| ≤
      2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2
  have hsub : (↑G : Set (Fin M)) ⊆ ψ ⁻¹' Metric.closedBall (meanSum f)
      (2 * Real.pi * Real.sqrt (meanSum f) / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
        (2 : ℝ) ^ (-(m_star : ℝ))) := by
    intro y hy
    simp only [Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [hsinθ_sq, hsinθ] at hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, ψ]
    have hsqrt_le : Real.sqrt a_tilde ≤ Real.sqrt (meanSum f) := Real.sqrt_le_sqrt ha_tilde_le
    have htri :=
      abs_add_le (Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - a_tilde) (a_tilde - meanSum f)
    rw [show Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - a_tilde + (a_tilde - meanSum f) =
          Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - meanSum f by ring,
        abs_sub_comm a_tilde (meanSum f)] at htri
    have hterm : 2 * Real.pi * Real.sqrt a_tilde / M ≤ 2 * Real.pi * Real.sqrt (meanSum f) / M :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity)
    linarith
  calc 8 / Real.pi ^ 2
      ≤ ∑ y ∈ G, A₀.prob f {y} := by
        have hsum_eq : ∑ y ∈ G, A₀.prob f {y} =
            ∑ y ∈ G, (1 / 2) *
              ((M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
                Complex.exp (Complex.I * (2 * (1 : ℝ) * (j.val : ℝ) * θ)) *
                  star (qftPhase M y.val j.val)‖ ^ 2 +
               (M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
                Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ)) *
                  star (qftPhase M y.val j.val)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hprob f y]
          congr 5
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; push_cast; ring
        rw [hsum_eq]; exact hqpe
    _ = A₀.prob f (↑G : Set (Fin M)) := by
        rw [A₀.prob_def]
        have hdisj : ∑ y ∈ G, A₀.prob f {y} =
            ∑ s ∈ Finset.univ.filter (fun s ↦ A₀.output s ∈ G),
              ‖(A₀.finalState f).ofLp s‖ ^ 2 := by
          simp_rw [A₀.prob_def]
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun s ↦ A₀.output s ∈ G)) (t := G) (g := A₀.output)
            (fun s hs ↦ (Finset.mem_filter.mp hs).2) (fun s ↦ ‖(A₀.finalState f).ofLp s‖ ^ 2)
          rw [← hfib]
          refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
          exact ⟨fun hs ↦ ⟨hs ▸ hy, hs⟩, fun h ↦ h.2⟩
        rw [hdisj]; congr 1
    _ ≤ A₀.prob f (ψ ⁻¹' Metric.closedBall (meanSum f)
          (2 * Real.pi * Real.sqrt (meanSum f) / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
            (2 : ℝ) ^ (-(m_star : ℝ)))) :=
        A₀.prob_mono f hsub

/-- Nonnegative bounded BHMT workhorse: for `B ≥ 0`, `M ≥ 1`, and `m_star : ℕ`, there is a
quantum algorithm with at most `4 * M` queries estimating `meanSum f` for all `f : ι → [0, B]`
within `2π √(B · meanSum f) / M + π² B / M² + B · 2^{-m_star}` with probability `≥ 3/4`. -/
theorem amplitudeEstimation_nonneg_bounded {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : ℝ} (hB : 0 ≤ B) (M : ℕ) (hM : 1 ≤ M) (m_star : ℕ) :
    ∃ (A : QuantumAlgorithm ι ℝ ℝ),
      A.numQueries ≤ 4 * M ∧
      ∀ (f : ι → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ B) →
        (3 / 4 : ℝ) ≤ A.prob f (Metric.closedBall (meanSum f)
          (2 * Real.pi * Real.sqrt (B * meanSum f) / M + Real.pi ^ 2 * B / (M : ℝ) ^ 2 +
            B * (2 : ℝ) ^ (-(m_star : ℝ)))) := by
  classical
  have h8pi : (3 / 4 : ℝ) ≤ 8 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
    linarith
  by_cases hB0 : B = 0
  · subst hB0
    let A₀ := constQuantumAlgorithm (R := ℝ) (Classical.arbitrary ι) (0 : ℝ)
    refine ⟨A₀, Nat.zero_le _, fun f hf ↦ ?_⟩
    have hf0 : ∀ x, f x = 0 := fun x ↦ le_antisymm (hf x).2 (hf x).1
    have hmean0 : meanSum f = 0 := by rw [meanSum_def]; simp [hf0]
    have hmem : (0 : ℝ) ∈ Metric.closedBall (meanSum f)
        (2 * Real.pi * Real.sqrt (0 * meanSum f) / M + Real.pi ^ 2 * 0 / (M : ℝ) ^ 2 +
          0 * (2 : ℝ) ^ (-(m_star : ℝ))) := by simp [hmean0]
    have hprob1 : A₀.prob f (Metric.closedBall (meanSum f) _) = 1 :=
      constQuantumAlgorithm_prob_of_mem _ f hmem
    linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    rcases amplitudeEstimation_unitInterval (ι := ι) M hM m_star with ⟨A₀, hnum, hprob⟩
    let Q' : QuantumQuery ι ℝ :=
      { m := A₀.query.m, m' := A₀.query.m', m'' := A₀.query.m'', hm := A₀.query.hm,
        Z := A₀.query.Z, hZ := A₀.query.hZ, τ := A₀.query.τ,
        β := fun z ↦ A₀.query.β (z / B) }
    let A' : QuantumAlgorithm ι ℝ ℝ :=
      { query := Q', numQueries := A₀.numQueries, unitaries := A₀.unitaries,
        initState := A₀.initState, output := fun i ↦ B * A₀.output i }
    have hunit : ∀ f : ι → ℝ, Q'.unitary f = A₀.query.unitary (fun x ↦ f x / B) := fun _ ↦ rfl
    have hfinal : ∀ f : ι → ℝ, A'.finalState f = A₀.finalState (fun x ↦ f x / B) := fun f ↦ by
      rw [A'.finalState_def, A₀.finalState_def, A'.evalOp_def, A₀.evalOp_def]
      have hev : ∀ (n : ℕ) (U : Fin (n + 1) → _),
          evalOpAux Q' f n U = evalOpAux A₀.query (fun x ↦ f x / B) n U := by
        intro n; induction n with
        | zero => intro U; rw [evalOpAux_zero, evalOpAux_zero]
        | succ _ ih => intro U; rw [evalOpAux_succ, evalOpAux_succ, ih, hunit]
      rw [hev]
    have hnum_le : A'.numQueries ≤ 4 * M := by
      change A₀.numQueries ≤ 4 * M
      omega
    refine ⟨A', hnum_le, fun f hf ↦ ?_⟩
    let g : ι → ℝ := fun x ↦ f x / B
    have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
      ⟨div_nonneg (hf x).1 hB, (div_le_one hBpos).mpr (hf x).2⟩
    have hmean_g : meanSum g = meanSum f / B := by
      dsimp only [g]; rw [meanSum_def, meanSum_def, ← Finset.sum_div]; ring
    have hA'prob : A'.prob f (Metric.closedBall (meanSum f)
        (2 * Real.pi * Real.sqrt (B * meanSum f) / M + Real.pi ^ 2 * B / (M : ℝ) ^ 2 +
          B * (2 : ℝ) ^ (-(m_star : ℝ)))) =
        A₀.prob g (Metric.closedBall (meanSum g)
          (2 * Real.pi * Real.sqrt (meanSum g) / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
            (2 : ℝ) ^ (-(m_star : ℝ)))) := by
      rw [A'.prob_def, A₀.prob_def]
      refine Finset.sum_congr ?_ fun i _ ↦ by rw [hfinal f]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall,
        Real.dist_eq, A', hmean_g]
      have hsub : B * A₀.output i - meanSum f = B * (A₀.output i - meanSum f / B) := by
        field_simp [ne_of_gt hBpos]
      have hsqrt : Real.sqrt (B * meanSum f) = B * Real.sqrt (meanSum f / B) := by
        calc Real.sqrt (B * meanSum f) = Real.sqrt (B ^ 2 * (meanSum f / B)) := by
              congr 1; field_simp [ne_of_gt hBpos]
          _ = Real.sqrt (B ^ 2) * Real.sqrt (meanSum f / B) := Real.sqrt_mul (sq_nonneg B) _
          _ = B * Real.sqrt (meanSum f / B) := by rw [Real.sqrt_sq hB]
      rw [hsub, abs_mul, abs_of_pos hBpos, hsqrt]
      have hrhs : 2 * Real.pi * (B * Real.sqrt (meanSum f / B)) / M +
            Real.pi ^ 2 * B / (M : ℝ) ^ 2 + B * (2 : ℝ) ^ (-(m_star : ℝ)) =
          B * (2 * Real.pi * Real.sqrt (meanSum f / B) / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
            (2 : ℝ) ^ (-(m_star : ℝ))) := by ring
      rw [hrhs]; exact mul_le_mul_iff_right₀ hBpos
    rw [hA'prob]; exact h8pi.trans (hprob g hg)

/-- Standard quantum summation upper bound for bounded functions: for any finite nonempty `ι`,
`B ≥ 0`, and `n ≥ 1`,
`minQueryErrorStd n meanSum {f : ι → ℝ | ∀ x, |f x| ≤ B} ≤ ENNReal.ofReal (262 * B / n)`. -/
theorem minQueryErrorStd_meanSum_bounded_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    minQueryErrorStd n (meanSum (ι := ι)) {f : ι → ℝ | ∀ x, |f x| ≤ B} ≤
      ENNReal.ofReal (262 * B / n) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hn4 : 4 ≤ n
  · let M : ℕ := n / 4
    have hM : 1 ≤ M := by omega
    have h4M_le : 4 * M ≤ n := by omega
    have hM_ge : (n : ℝ) / 8 ≤ M := by
      have hR : (n : ℝ) ≤ 8 * M := by exact_mod_cast (show n ≤ 8 * M by omega)
      linarith
    rcases amplitudeEstimation_nonneg_bounded (ι := ι) (B := 2 * B) (by linarith) M hM n with
      ⟨A₀, hnum, hprob⟩
    let Q' : QuantumQuery ι ℝ :=
      { m := A₀.query.m, m' := A₀.query.m', m'' := A₀.query.m'', hm := A₀.query.hm,
        Z := A₀.query.Z, hZ := A₀.query.hZ, τ := A₀.query.τ,
        β := fun z ↦ A₀.query.β (z + B) }
    let A' : QuantumAlgorithm ι ℝ ℝ :=
      { query := Q', numQueries := A₀.numQueries, unitaries := A₀.unitaries,
        initState := A₀.initState, output := fun i ↦ A₀.output i - B }
    have hunit : ∀ f : ι → ℝ, Q'.unitary f = A₀.query.unitary (fun x ↦ f x + B) := fun _ ↦ rfl
    have hfinal : ∀ f : ι → ℝ, A'.finalState f = A₀.finalState (fun x ↦ f x + B) := fun f ↦ by
      rw [A'.finalState_def, A₀.finalState_def, A'.evalOp_def, A₀.evalOp_def]
      have hev : ∀ (k : ℕ) (U : Fin (k + 1) → _),
          evalOpAux Q' f k U = evalOpAux A₀.query (fun x ↦ f x + B) k U := by
        intro k; induction k with
        | zero => intro U; rw [evalOpAux_zero, evalOpAux_zero]
        | succ _ ih => intro U; rw [evalOpAux_succ, evalOpAux_succ, ih, hunit]
      rw [hev]
    have hnum_le : A'.numQueries ≤ n := hnum.trans h4M_le
    rw [minQueryErrorStd_def]
    refine (minQueryError_le_of_alg A' hnum_le _ _ _).trans (iSup₂_le fun f hf ↦ ?_)
    apply A'.funError_le_of_prob_nonneg _ _ _ (div_nonneg (by positivity) (le_of_lt hn_pos))
    let g : ι → ℝ := fun x ↦ f x + B
    have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 2 * B := fun x ↦ by
      have hx := abs_le.mp (hf x); dsimp only [g]; constructor <;> linarith
    have hmean_g : meanSum g = meanSum f + B := by
      dsimp only [g]; rw [meanSum_def, meanSum_def, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_add]
      have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hN), one_mul]
    have hmean_g_le : meanSum g ≤ 2 * B := by
      rw [meanSum_def]
      have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, g x
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, (2 * B) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ (hg x).2) (by positivity)
        _ = 2 * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hN), one_mul]
    have hsqrt_le : Real.sqrt (2 * B * meanSum g) ≤ 2 * B := by
      calc Real.sqrt (2 * B * meanSum g) ≤ Real.sqrt ((2 * B) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * B := Real.sqrt_sq (by linarith)
    have h2pow : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / (n : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ hn_pos (by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n)))
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hinvM : (M : ℝ)⁻¹ ≤ 8 / (n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hM_pos]
      have h1 : (1 : ℝ) ≤ (8 / (n : ℝ)) * ((n : ℝ) / 8) := by
        field_simp [ne_of_gt hn_pos]; norm_num
      have h2 : (8 / (n : ℝ)) * ((n : ℝ) / 8) ≤ (8 / (n : ℝ)) * M :=
        mul_le_mul_of_nonneg_left hM_ge (by positivity)
      linarith
    have hrad_le : 2 * Real.pi * Real.sqrt (2 * B * meanSum g) / M +
        Real.pi ^ 2 * (2 * B) / (M : ℝ) ^ 2 + 2 * B * (2 : ℝ) ^ (-(n : ℝ)) ≤ 262 * B / n := by
      have h1 : 2 * Real.pi * Real.sqrt (2 * B * meanSum g) / M ≤ 4 * Real.pi * B * (8 / n) := by
        calc 2 * Real.pi * Real.sqrt (2 * B * meanSum g) / M
            ≤ 2 * Real.pi * (2 * B) / M := by gcongr
          _ = 4 * Real.pi * B * (M : ℝ)⁻¹ := by ring
          _ ≤ 4 * Real.pi * B * (8 / n) := mul_le_mul_of_nonneg_left hinvM (by positivity)
      have h2 : Real.pi ^ 2 * (2 * B) / (M : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * B * (8 / n) := by
        calc Real.pi ^ 2 * (2 * B) / (M : ℝ) ^ 2
            ≤ Real.pi ^ 2 * (2 * B) / M :=
              div_le_div_of_nonneg_left (by positivity) hM_pos (by nlinarith)
          _ = 2 * Real.pi ^ 2 * B * (M : ℝ)⁻¹ := by ring
          _ ≤ 2 * Real.pi ^ 2 * B * (8 / n) := mul_le_mul_of_nonneg_left hinvM (by positivity)
      have h3 : 2 * B * (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 * B / n := by
        calc 2 * B * (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 * B * (1 / n) :=
              mul_le_mul_of_nonneg_left h2pow (by linarith)
          _ = 2 * B / n := by ring
      have hcoeff : (32 * Real.pi + 16 * Real.pi ^ 2 + 2) * B / n ≤ 262 * B / n := by
        have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hB) (le_of_lt hn_pos)
      linarith [show 4 * Real.pi * B * (8 / n) + 2 * Real.pi ^ 2 * B * (8 / n) + 2 * B / n =
        (32 * Real.pi + 16 * Real.pi ^ 2 + 2) * B / n by ring]
    have hA'eq : A'.prob f (Metric.closedBall (meanSum f) (262 * B / n)) =
        A₀.prob g (Metric.closedBall (meanSum g) (262 * B / n)) := by
      rw [A'.prob_def, A₀.prob_def]
      refine Finset.sum_congr ?_ fun i _ ↦ by rw [hfinal f]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall,
        Real.dist_eq, A', hmean_g]
      rw [show A₀.output i - B - meanSum f = A₀.output i - (meanSum f + B) by ring]
    rw [hA'eq, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    exact (hprob g hg).trans (A₀.prob_mono g (Metric.closedBall_subset_closedBall hrad_le))
  · have hn_le3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hB_le : B ≤ 262 * B / n := by
      rw [le_div_iff₀ hn_pos]
      nlinarith
    rw [minQueryErrorStd_def]
    calc minQueryError n (meanSum (ι := ι)) {f : ι → ℝ | ∀ x, |f x| ≤ B} (1 / 4)
        ≤ minQueryError 0 (meanSum (ι := ι)) {f : ι → ℝ | ∀ x, |f x| ≤ B} (1 / 4) :=
          minQueryError_antitone_queries (Nat.zero_le n) _ _ _
      _ ≤ ENNReal.ofReal B := by
          refine minQueryError_zero_query_le _ _ (1 / 4) (by norm_num) 0 hB fun f hf ↦ ?_
          rw [Real.dist_eq, sub_zero]
          exact (abs_meanSum_le_discreteLpNorm le_top f).trans
            (discreteLpNorm_le_of_forall_le ENNReal.zero_lt_top f hB hf)
      _ ≤ ENNReal.ofReal (262 * B / n) := ENNReal.ofReal_le_ofReal hB_le

/-- Standard quantum summation upper bound on the normalized discrete $L_\infty$ unit ball
`discreteLpBall ⊤`: for any finite nonempty `ι` and `n ≥ 1`,
`minQueryErrorStd n meanSum (discreteLpBall ⊤) ≤ ENNReal.ofReal (262 / n)`. -/
theorem minQueryErrorStd_meanSum_discreteLpBall_top_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 1 ≤ n) :
    minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall ⊤) ≤ ENNReal.ofReal (262 / n) := by
  have hsub : discreteLpBall (ι := ι) ⊤ ⊆ {f : ι → ℝ | ∀ x, |f x| ≤ 1} := by
    intro f hf x
    simpa using abs_apply_le_of_mem_discreteLpBall le_top hf x
  rw [minQueryErrorStd_def]
  calc minQueryError n (meanSum (ι := ι)) (discreteLpBall ⊤) (1 / 4)
      ≤ minQueryError n (meanSum (ι := ι)) {f : ι → ℝ | ∀ x, |f x| ≤ 1} (1 / 4) :=
        minQueryError_mono_set n _ hsub (1 / 4)
    _ = minQueryErrorStd n (meanSum (ι := ι)) {f : ι → ℝ | ∀ x, |f x| ≤ 1} :=
        (minQueryErrorStd_def _ _ _).symm
    _ ≤ ENNReal.ofReal (262 * 1 / n) := minQueryErrorStd_meanSum_bounded_le zero_le_one hn
    _ = ENNReal.ofReal (262 / n) := by rw [mul_one]

end AmplitudeEstimationTheorems

end QuantumQuery

end
