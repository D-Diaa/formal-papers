module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-!
# Gelfand Numbers, Bernstein Numbers, and Algebraic $s$-Number Calculus

Gelfand numbers `ContinuousLinearMap.gelfandNumber` ($c_n(T)$), Bernstein numbers
`ContinuousLinearMap.bernsteinNumber` ($b_n(T)$), their algebraic calculus over arbitrary
nontrivially normed fields, the universal algebraic hierarchy $b_n(T) \le c_n(T) \le a_n(T)$ and
$d_n(T) \le a_n(T)$, and the strict Pietsch $s$-number sequence structure on
`TauCeti.SNumbers.gelfand`.

## Main declarations

* `ContinuousLinearMap.gelfandNumber`, `ContinuousLinearMap.gelfandNumber_def`,
  `ContinuousLinearMap.gelfandNumber_le`, `ContinuousLinearMap.le_gelfandNumber_iff`,
  `ContinuousLinearMap.exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt`: definition and
  characterization of Gelfand numbers $c_n(T)$ via subspaces of codimension at most $n$.
* `ContinuousLinearMap.gelfandNumber_add_index_le`,
  `ContinuousLinearMap.gelfandNumber_comp_add_le_mul`,
  `ContinuousLinearMap.gelfandNumber_linearIsometry_comp`,
  `ContinuousLinearMap.gelfandNumber_id`: algebraic calculus, codomain isometric extension
  invariance, and identity normalization for $c_n(T)$.
* `ContinuousLinearMap.bernsteinNumber`, `ContinuousLinearMap.bernsteinNumber_def`,
  `ContinuousLinearMap.le_bernsteinNumber`, `ContinuousLinearMap.bernsteinNumber_le_iff`,
  `ContinuousLinearMap.bernsteinNumber_comp_comp_le`, `ContinuousLinearMap.bernsteinNumber_id`:
  definition, characterization, two-sided ideal bound, and identity normalization for $b_n(T)$.
* `ContinuousLinearMap.bernsteinNumber_le_gelfandNumber`,
  `ContinuousLinearMap.gelfandNumber_le_singularValue`,
  `ContinuousLinearMap.kolmogorovNumber_le_singularValue`,
  `ContinuousLinearMap.max_gelfandNumber_kolmogorovNumber_le_singularValue`: algebraic inequalities
  $b_n(T) \le c_n(T) \le a_n(T)$ and $d_n(T) \le a_n(T)$ over any nontrivially normed field.
* `TauCeti.SNumbers.gelfand`, `TauCeti.SNumbers.gelfand_apply`,
  `TauCeti.SNumbers.isStrictSNumberSequence_gelfand`,
  `TauCeti.SNumbers.isSNumberSequence_gelfand`: strict Pietsch $s$-number sequence structure.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap
section Seminormed

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The `n`-th Gelfand number `cₙ(T) = ⨅ (M : codim ≤ n), ‖T ∘L M.subtypeL‖₊`. -/
noncomputable def gelfandNumber (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  ⨅ M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ n}, ‖T ∘L M.1.subtypeL‖₊

/-- Definitional formula for `ContinuousLinearMap.gelfandNumber`. -/
theorem gelfandNumber_def (T : E →L[𝕜] F) (n : ℕ) : T.gelfandNumber n =
    ⨅ M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ n}, ‖T ∘L M.1.subtypeL‖₊ := (rfl)

private instance instNonemptySubmoduleRankLe (n : ℕ) :
    Nonempty {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ n} :=
  ⟨⟨⊤, by simp⟩⟩

/-- Every subspace of codimension at most `n` bounds `cₙ(T)` from above. -/
theorem gelfandNumber_le (T : E →L[𝕜] F) {n : ℕ} {M : Submodule 𝕜 E}
    (hM : Module.rank 𝕜 (E ⧸ M) ≤ n) : T.gelfandNumber n ≤ ‖T ∘L M.subtypeL‖₊ :=
  ciInf_le (f := fun M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ n} ↦
    ‖T ∘L M.1.subtypeL‖₊) (OrderBot.bddBelow _) ⟨M, hM⟩

/-- Lower-bound characterization of `cₙ(T)` across subspaces of codimension at most `n`. -/
theorem le_gelfandNumber_iff {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0} : c ≤ T.gelfandNumber n ↔
    ∀ M : Submodule 𝕜 E, Module.rank 𝕜 (E ⧸ M) ≤ n → c ≤ ‖T ∘L M.subtypeL‖₊ :=
  (le_ciInf_iff (OrderBot.bddBelow _)).trans Subtype.forall

/-- If `cₙ(T) < c`, some subspace of codimension at most `n` gives restriction norm `< c`. -/
theorem exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0}
    (h : T.gelfandNumber n < c) :
    ∃ M : Submodule 𝕜 E, Module.rank 𝕜 (E ⧸ M) ≤ n ∧ ‖T ∘L M.subtypeL‖₊ < c :=
  let ⟨⟨M, hM⟩, hlt⟩ := exists_lt_of_ciInf_lt h; ⟨M, hM, hlt⟩

/-- Gelfand numbers decrease with the index `n`. -/
theorem antitone_gelfandNumber (T : E →L[𝕜] F) : Antitone T.gelfandNumber := fun _ _ hmn ↦
  le_gelfandNumber_iff.mpr fun _ hM ↦ T.gelfandNumber_le (hM.trans (by exact_mod_cast hmn))

/-- Every Gelfand number is bounded above by `‖T‖₊`. -/
theorem gelfandNumber_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) : T.gelfandNumber n ≤ ‖T‖₊ :=
  (T.gelfandNumber_le (M := ⊤) (by simp)).trans <| (opNNNorm_comp_le T _).trans
    (mul_le_of_le_one_right' (by exact_mod_cast (⊤ : Submodule 𝕜 E).norm_subtypeL_le))

/-- The zeroth Gelfand number is the operator norm `‖T‖₊`. -/
@[simp, grind =] theorem gelfandNumber_zero (T : E →L[𝕜] F) : T.gelfandNumber 0 = ‖T‖₊ := by
  refine (T.gelfandNumber_le_nnnorm 0).antisymm (le_gelfandNumber_iff.mpr fun M hM ↦ ?_)
  have : Subsingleton (E ⧸ M) := rank_zero_iff.mp (le_antisymm (by simpa using hM) bot_le)
  have htop : M = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
    (Submodule.Quotient.mk_eq_zero M).mp (Subsingleton.elim _ _)
  subst htop; exact_mod_cast T.opNorm_le_bound (norm_nonneg _) fun x ↦
    (T ∘L (⊤ : Submodule 𝕜 E).subtypeL).le_opNorm ⟨x, trivial⟩

/-- Gelfand numbers of the zero operator vanish. -/
@[simp, grind =] theorem zero_gelfandNumber (n : ℕ) : (0 : E →L[𝕜] F).gelfandNumber n = 0 := by
  simpa using (0 : E →L[𝕜] F).gelfandNumber_le_nnnorm n

/-- Rank at most `n` forces `cₙ(T) = 0`. -/
theorem gelfandNumber_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.gelfandNumber n = 0 := by
  have hle := (T : E →ₗ[𝕜] F).quotKerEquivRange.lift_rank_eq.le.trans (Cardinal.lift_le.mpr hT)
  have hker : Module.rank 𝕜 (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≤ n := by
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using hle
  simpa [show T ∘L (LinearMap.ker (T : E →ₗ[𝕜] F)).subtypeL = 0 by ext x; exact x.2] using
    T.gelfandNumber_le hker

/-- Mixed-index subadditivity `c_{m+n}(S + T) ≤ c_m(S) + c_n(T)`. -/
theorem gelfandNumber_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).gelfandNumber (m + n) ≤ S.gelfandNumber m + T.gelfandNumber n := by
  rw [gelfandNumber_def S, gelfandNumber_def T]; refine NNReal.le_iInf_add_iInf fun M₁ M₂ ↦ ?_
  let f : E →ₗ[𝕜] (E ⧸ M₁.1) × (E ⧸ M₂.1) := M₁.1.mkQ.prod M₂.1.mkQ
  have hrank : Module.rank 𝕜 (E ⧸ (M₁.1 ⊓ M₂.1)) ≤ ↑(m + n) := by
    rw [← (by ext x; simp [f] : LinearMap.ker f = M₁.1 ⊓ M₂.1), f.quotKerEquivRange.rank_eq]
    refine (Submodule.rank_le _).trans ?_
    rw [rank_prod, Cardinal.lift_id, Cardinal.lift_id, Nat.cast_add]; exact add_le_add M₁.2 M₂.2
  refine ((S + T).gelfandNumber_le hrank).trans ?_; rw [add_comp]
  exact (nnNorm_add_le _ _).trans (add_le_add
    (opNNNorm_le_bound _ _ fun x ↦ (S ∘L M₁.1.subtypeL).le_opNorm ⟨x.1, x.2.1⟩)
    (opNNNorm_le_bound _ _ fun x ↦ (T ∘L M₂.1.subtypeL).le_opNorm ⟨x.1, x.2.2⟩))

/-- Perturbative triangle inequality `c_n(S + T) ≤ c_n(S) + ‖T‖₊`. -/
theorem gelfandNumber_add_le (S T : E →L[𝕜] F) (n : ℕ) :
    (S + T).gelfandNumber n ≤ S.gelfandNumber n + ‖T‖₊ := by
  simpa using S.gelfandNumber_add_index_le T n 0

/-- Mixed-index submultiplicativity `c_{m+n}(B ∘L T) ≤ c_m(B) * c_n(T)`. -/
theorem gelfandNumber_comp_add_le_mul (B : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    (B ∘L T).gelfandNumber (m + n) ≤ B.gelfandNumber m * T.gelfandNumber n := by
  rw [gelfandNumber_def B, gelfandNumber_def T, NNReal.iInf_mul]
  refine le_ciInf fun N ↦ ?_; rw [NNReal.mul_iInf]; refine le_ciInf fun M ↦ ?_
  set K : Submodule 𝕜 M.1 := N.1.comap ((T : E →ₗ[𝕜] F).comp M.1.subtype)
  set L : Submodule 𝕜 E := K.map M.1.subtype; have hLM : L ≤ M.1 := Submodule.map_subtype_le M.1 K
  have hK_codim : Module.rank 𝕜 (M.1 ⧸ K) ≤ m := by
    let φ : M.1 →ₗ[𝕜] F ⧸ N.1 := N.1.mkQ.comp ((T : E →ₗ[𝕜] F).comp M.1.subtype)
    have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans N.2))
    rwa [show LinearMap.ker φ = K by ext x; simp [φ, K],
      Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  have hL_codim : Module.rank 𝕜 (E ⧸ L) ≤ ↑(m + n) := by
    let ψ : E ⧸ L →ₗ[𝕜] E ⧸ M.1 := Submodule.factor hLM
    let ι : (M.1 ⧸ K) →ₗ[𝕜] (E ⧸ L) := K.liftQ (L.mkQ.comp M.1.subtype) fun x hx ↦ by
      simpa [L, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hx
    have hkerψ : LinearMap.ker ψ ≤ LinearMap.range ι := fun q hq ↦ by
      obtain ⟨x, rfl⟩ := L.mkQ_surjective q
      exact ⟨Submodule.Quotient.mk ⟨x, by simpa [ψ, Submodule.Quotient.mk_eq_zero] using hq⟩, rfl⟩
    have h1 := Submodule.rank_quotient_add_rank (LinearMap.ker ψ)
    rw [(ψ.quotKerEquivOfSurjective (Submodule.factor_surjective hLM)).rank_eq] at h1
    have hker_le : Module.rank 𝕜 (LinearMap.ker ψ) ≤ m := (Submodule.rank_mono hkerψ).trans <| by
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using
        (lift_rank_range_le ι).trans (Cardinal.lift_le.mpr hK_codim)
    rw [← h1, Nat.cast_add, add_comm]; exact add_le_add hker_le M.2
  refine ((B ∘L T).gelfandNumber_le hL_codim).trans ?_
  let T' : L →L[𝕜] N.1 := (T ∘L L.subtypeL).codRestrict N.1
    (by rintro ⟨_, ⟨⟨_, _⟩, hxK, rfl⟩⟩; exact hxK)
  rw [show (B ∘L T) ∘L L.subtypeL = (B ∘L N.1.subtypeL) ∘L T' by ext; rfl]
  exact (opNNNorm_comp_le _ _).trans (mul_le_mul_right
    (opNNNorm_le_bound _ _ fun x ↦ (T ∘L M.1.subtypeL).le_opNorm ⟨x.1, hLM x.2⟩) _)

/-- Postcomposition bound `c_n(B ∘L T) ≤ ‖B‖₊ * c_n(T)`. -/
theorem gelfandNumber_comp_le_left (B : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (B ∘L T).gelfandNumber n ≤ ‖B‖₊ * T.gelfandNumber n := by
  simpa using B.gelfandNumber_comp_add_le_mul T 0 n

/-- Precomposition bound `c_n(T ∘L A) ≤ c_n(T) * ‖A‖₊`. -/
theorem gelfandNumber_comp_le_right (T : F →L[𝕜] G) (A : E →L[𝕜] F) (n : ℕ) :
    (T ∘L A).gelfandNumber n ≤ T.gelfandNumber n * ‖A‖₊ := by
  simpa using T.gelfandNumber_comp_add_le_mul A n 0

/-- Two-sided ideal inequality `c_n(B ∘L T ∘L A) ≤ ‖B‖₊ * c_n(T) * ‖A‖₊`. -/
theorem gelfandNumber_comp_comp_le (B : G →L[𝕜] H) (T : F →L[𝕜] G) (A : E →L[𝕜] F) (n : ℕ) :
    (B ∘L T ∘L A).gelfandNumber n ≤ ‖B‖₊ * T.gelfandNumber n * ‖A‖₊ :=
  (B.gelfandNumber_comp_le_left (T ∘L A) n).trans <|
    (mul_le_mul_right (T.gelfandNumber_comp_le_right A n) ‖B‖₊).trans_eq (mul_assoc _ _ _).symm

/-- Scalar homogeneity `c_n(c • T) = ‖c‖₊ * c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).gelfandNumber n = ‖c‖₊ * T.gelfandNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).gelfandNumber n ≤ ‖a‖₊ * S.gelfandNumber n := by
    rw [gelfandNumber_def S, NNReal.mul_iInf]
    refine le_ciInf fun M ↦ ((a • S).gelfandNumber_le M.2).trans ?_
    rw [smul_comp]; exact nnNorm_smul_le a (S ∘L M.1.subtypeL)
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.gelfandNumber n = ‖c‖₊ * (c⁻¹ • c • T).gelfandNumber n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).gelfandNumber n) := by gcongr; exact hle _ _
    _ = (c • T).gelfandNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `c_n(-T) = c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).gelfandNumber n = T.gelfandNumber n := by simpa using gelfandNumber_smul (-1 : 𝕜) T n

/-- Codomain isometric extension invariance `c_n(J ∘L T) = c_n(T)`. -/
theorem gelfandNumber_linearIsometry_comp (J : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (J.toContinuousLinearMap ∘L T).gelfandNumber n = T.gelfandNumber n := by
  simp only [gelfandNumber_def]; congr 1; funext M; apply NNReal.coe_injective
  simp only [coe_nnNorm, comp_assoc]; exact J.norm_toContinuousLinearMap_comp

/-- Universal dominance `c_n(T) ≤ a_n(T)` over any nontrivially normed field. -/
theorem gelfandNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    T.gelfandNumber n ≤ T.singularValue n :=
  le_singularValue_iff.mpr fun R hR ↦ by
    simpa [sub_add_cancel, gelfandNumber_eq_zero_of_rank_le hR] using
      (T - R).gelfandNumber_add_index_le R 0 n

/-- Universal dominance `d_n(T) ≤ a_n(T)` over any nontrivially normed field. -/
theorem kolmogorovNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    T.kolmogorovNumber n ≤ T.singularValue n :=
  le_singularValue_iff.mpr fun R hR ↦ by
    simpa [kolmogorovNumber_eq_zero_of_rank_le hR] using R.kolmogorovNumber_add_le (T - R) n

/-- Over any nontrivially normed field, `max (c_n(T)) (d_n(T)) ≤ a_n(T)`. -/
theorem max_gelfandNumber_kolmogorovNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    max (T.gelfandNumber n) (T.kolmogorovNumber n) ≤ T.singularValue n :=
  max_le (T.gelfandNumber_le_singularValue n) (T.kolmogorovNumber_le_singularValue n)

/-- The `n`-th Bernstein number `bₙ(T)` is the supremum of `0` and all coercivity bounds `r : ℝ≥0`
attained by `T` on subspaces `V ≤ E` with `Module.rank 𝕜 V > n`. -/
noncomputable def bernsteinNumber (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  sSup (insert 0 {r : ℝ≥0 | ∃ V : Submodule 𝕜 E,
    (n : Cardinal) < Module.rank 𝕜 V ∧ ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖})

/-- Definitional formula for `ContinuousLinearMap.bernsteinNumber`. -/
theorem bernsteinNumber_def (T : E →L[𝕜] F) (n : ℕ) : T.bernsteinNumber n =
    sSup (insert 0 {r : ℝ≥0 | ∃ V : Submodule 𝕜 E,
      (n : Cardinal) < Module.rank 𝕜 V ∧ ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖}) := (rfl)

/-- If `Module.rank 𝕜 E ≤ n`, then `bₙ(T) = 0`. -/
theorem bernsteinNumber_eq_zero_of_rank_domain_le (T : E →L[𝕜] F) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : T.bernsteinNumber n = 0 := by
  rw [bernsteinNumber_def]
  suffices {r : ℝ≥0 | ∃ V : Submodule 𝕜 E,
      (n : Cardinal) < Module.rank 𝕜 V ∧ ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖} = ∅ by simp [this]
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun V hV ↦ absurd ((Submodule.rank_le V).trans hE) hV.not_ge

end Seminormed

section NormedDomain

variable {𝕜 W E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Identity normalization of Gelfand numbers on any normed space `E`. -/
@[simp, grind =] theorem gelfandNumber_id (n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).gelfandNumber n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  split_ifs with hn
  · refine le_antisymm ?_ (le_gelfandNumber_iff.mpr fun M hM ↦ ?_)
    · refine ((ContinuousLinearMap.id 𝕜 E).gelfandNumber_le (M := ⊤) (by simp)).trans ?_
      rw [id_comp]; exact_mod_cast (⊤ : Submodule 𝕜 E).norm_subtypeL_le
    · have hne : M ≠ ⊥ := by
        rintro rfl; have h1 := Submodule.rank_quotient_add_rank (⊥ : Submodule 𝕜 E)
        rw [rank_bot, add_zero] at h1; exact hn.not_ge (h1 ▸ hM)
      obtain ⟨x, hxM, hx0⟩ := (Submodule.ne_bot_iff M).mp hne
      rw [id_comp]; exact_mod_cast le_of_mul_le_mul_right
        (by simpa using M.subtypeL.le_opNorm ⟨x, hxM⟩) (norm_pos_iff.mpr hx0)
  · exact gelfandNumber_eq_zero_of_rank_le ((LinearMap.rank_le_domain _).trans (le_of_not_gt hn))

private theorem bernsteinSet_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) :
    ∀ r ∈ insert (0 : ℝ≥0) {r : ℝ≥0 | ∃ V : Submodule 𝕜 E,
      (n : Cardinal) < Module.rank 𝕜 V ∧ ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖}, r ≤ ‖T‖₊ := by
  rintro r (rfl | ⟨V, hV, hr⟩); · exact bot_le
  have hpos : (0 : Cardinal) < Module.rank 𝕜 V := (Nat.cast_nonneg n).trans_lt hV
  obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).mp fun h0 ↦
    lt_irrefl (0 : Cardinal) (by rwa [h0, rank_bot] at hpos)
  exact_mod_cast le_of_mul_le_mul_right ((hr x hxV).trans (T.le_opNorm x)) (norm_pos_iff.mpr hx0)

/-- Any `r`-coercive subspace of dimension `> n` bounds `bₙ(T)` from below. -/
theorem le_bernsteinNumber (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : (n : Cardinal) < Module.rank 𝕜 V) {r : ℝ≥0}
    (hr : ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖) : r ≤ T.bernsteinNumber n :=
  le_csSup ⟨‖T‖₊, bernsteinSet_le_nnnorm T n⟩ (Or.inr ⟨V, hV, hr⟩)

/-- Upper-bound characterization of `bₙ(T)` on a normed domain `E`. -/
theorem bernsteinNumber_le_iff {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0} : T.bernsteinNumber n ≤ c ↔
    ∀ (r : ℝ≥0) (V : Submodule 𝕜 E), (n : Cardinal) < Module.rank 𝕜 V →
      (∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖) → r ≤ c := by
  rw [bernsteinNumber_def, csSup_le_iff ⟨‖T‖₊, bernsteinSet_le_nnnorm T n⟩
    (Set.insert_nonempty _ _)]
  exact ⟨fun h r V hV hr ↦ h r (Or.inr ⟨V, hV, hr⟩),
    by rintro h r (rfl | ⟨V, hV, hr⟩); exacts [bot_le, h r V hV hr]⟩

/-- Every Bernstein number on a normed domain is bounded above by `‖T‖₊`. -/
theorem bernsteinNumber_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) : T.bernsteinNumber n ≤ ‖T‖₊ :=
  csSup_le (Set.insert_nonempty _ _) (bernsteinSet_le_nnnorm T n)

/-- On a normed domain `E`, `b₀(T) = ‖T‖₊`. -/
@[simp, grind =] theorem bernsteinNumber_zero (T : E →L[𝕜] F) : T.bernsteinNumber 0 = ‖T‖₊ := by
  refine (T.bernsteinNumber_le_nnnorm 0).antisymm ?_; by_contra! hlt
  have hlt' : (T.bernsteinNumber 0 : ℝ) < ‖T‖ := by exact_mod_cast hlt
  set r : ℝ≥0 := (T.bernsteinNumber 0 + ‖T‖₊) / 2
  have hbr : T.bernsteinNumber 0 < r := by
    change (T.bernsteinNumber 0 : ℝ) < ((T.bernsteinNumber 0 + ‖T‖₊) / 2 : ℝ≥0); push_cast; linarith
  have hrT : (r : ℝ) < ‖T‖ := by
    change (((T.bernsteinNumber 0 + ‖T‖₊) / 2 : ℝ≥0) : ℝ) < ‖T‖; push_cast; linarith
  obtain ⟨x, hx0, hrx⟩ : ∃ x : E, x ≠ 0 ∧ (r : ℝ) * ‖x‖ < ‖T x‖ := by
    by_contra! hle
    exact hrT.not_ge (T.opNorm_le_bound r.2 fun x ↦ by
      by_cases hx : x = 0; exacts [by simp [hx], hle x hx])
  have hrank : (0 : Cardinal) < Module.rank 𝕜 (𝕜 ∙ x) := rank_pos_iff_nontrivial.mpr
    ⟨⟨0, ⟨x, Submodule.mem_span_singleton_self x⟩, Subtype.coe_ne_coe.mp hx0.symm⟩⟩
  refine hbr.not_ge (T.le_bernsteinNumber hrank fun y hy ↦ ?_)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hrx.le (norm_nonneg a)

/-- Bernstein numbers decrease with the index `n`. -/
theorem antitone_bernsteinNumber (T : E →L[𝕜] F) : Antitone T.bernsteinNumber := fun _ _ hmn ↦
  bernsteinNumber_le_iff.mpr fun _ _ hV hr ↦
    T.le_bernsteinNumber ((Nat.cast_le.mpr hmn).trans_lt hV) hr

/-- Bernstein numbers of the zero operator vanish. -/
@[simp, grind =] theorem zero_bernsteinNumber (n : ℕ) : (0 : E →L[𝕜] F).bernsteinNumber n = 0 := by
  simpa using (0 : E →L[𝕜] F).bernsteinNumber_le_nnnorm n

/-- Scalar homogeneity `b_n(c • T) = ‖c‖₊ * b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).bernsteinNumber n = ‖c‖₊ * T.bernsteinNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).bernsteinNumber n ≤ ‖a‖₊ * S.bernsteinNumber n := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    refine bernsteinNumber_le_iff.mpr fun r V hV hr ↦
      (div_le_iff₀' (pos_iff_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha))).mp
        (S.le_bernsteinNumber hV fun x hxV ↦ ?_)
    rw [NNReal.coe_div, coe_nnNorm, div_mul_eq_mul_div, div_le_iff₀' (norm_pos_iff.mpr ha)]
    simpa [smul_apply, norm_smul] using hr x hxV
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.bernsteinNumber n = ‖c‖₊ * (c⁻¹ • c • T).bernsteinNumber n := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).bernsteinNumber n) := by gcongr; exact hle _ _
    _ = (c • T).bernsteinNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `b_n(-T) = b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).bernsteinNumber n = T.bernsteinNumber n := by simpa using bernsteinNumber_smul (-1 : 𝕜) T n

/-- Two-sided ideal inequality `b_n(B ∘L T ∘L A) ≤ ‖B‖₊ * b_n(T) * ‖A‖₊`. -/
theorem bernsteinNumber_comp_comp_le (B : F →L[𝕜] G) (T : E →L[𝕜] F) (A : W →L[𝕜] E) (n : ℕ) :
    (B ∘L T ∘L A).bernsteinNumber n ≤ ‖B‖₊ * T.bernsteinNumber n * ‖A‖₊ := by
  refine bernsteinNumber_le_iff.mpr fun r V hV hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0; · exact bot_le
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hV_pos : (0 : Cardinal) < Module.rank 𝕜 V := (Nat.cast_nonneg n).trans_lt hV
  obtain ⟨w₀, hw₀V, hw₀0⟩ := (Submodule.ne_bot_iff V).mp fun h0 ↦
    lt_irrefl (0 : Cardinal) (by rwa [h0, rank_bot] at hV_pos)
  have hBTA_pos : 0 < ‖B (T (A w₀))‖ := (mul_pos hr_pos (norm_pos_iff.mpr hw₀0)).trans_le
    (hr w₀ hw₀V)
  have hB_pos : 0 < ‖B‖ := by
    by_contra! hB0
    linarith [(B.le_opNorm (T (A w₀))).trans (mul_nonpos_of_nonpos_of_nonneg hB0 (norm_nonneg _))]
  have hA_pos : 0 < ‖A‖ := by
    by_contra! hA0
    have : A w₀ = 0 := norm_le_zero_iff.mp
      ((A.le_opNorm w₀).trans (mul_nonpos_of_nonpos_of_nonneg hA0 (norm_nonneg _)))
    simp [this] at hBTA_pos
  have hinj : Function.Injective ((A : W →ₗ[𝕜] E).domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨w, hwV⟩ hw_ker
    have h0 : (r : ℝ) * ‖w‖ ≤ 0 := by simpa [show A w = 0 from hw_ker] using hr w hwV
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hr_pos)
      (norm_nonneg _)))
  set U : Submodule 𝕜 E := V.map (A : W →ₗ[𝕜] E)
  have hU_rank : (n : Cardinal) < Module.rank 𝕜 U := by
    have heq := (LinearEquiv.ofInjective _ hinj).lift_rank_eq
    rw [show LinearMap.range ((A : W →ₗ[𝕜] E).domRestrict V) = U by ext; simp [U]] at heq
    exact Cardinal.nat_lt_lift_iff.mp (heq ▸ Cardinal.nat_lt_lift_iff.mpr hV)
  have hBA_pos : (0 : ℝ≥0) < ‖B‖₊ * ‖A‖₊ :=
    mul_pos (by exact_mod_cast hB_pos) (by exact_mod_cast hA_pos)
  refine (div_le_iff₀ hBA_pos).mp (T.le_bernsteinNumber hU_rank ?_) |>.trans_eq (by ring)
  rintro _ ⟨w, hwV, rfl⟩; change ((r : ℝ) / (‖B‖ * ‖A‖)) * ‖A w‖ ≤ ‖T (A w)‖
  rw [div_mul_eq_mul_div, div_le_iff₀' (mul_pos hB_pos hA_pos)]
  calc (r : ℝ) * ‖A w‖ ≤ ‖A‖ * ((r : ℝ) * ‖w‖) := by nlinarith [A.le_opNorm w, r.2]
    _ ≤ ‖A‖ * ‖B (T (A w))‖ := mul_le_mul_of_nonneg_left (hr w hwV) hA_pos.le
    _ ≤ ‖B‖ * ‖A‖ * ‖T (A w)‖ := by nlinarith [B.le_opNorm (T (A w)), hA_pos.le]

/-- Universal algebraic dominance `b_n(T) ≤ c_n(T)` over any nontrivially normed field. -/
theorem bernsteinNumber_le_gelfandNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n ≤ T.gelfandNumber n := by
  refine bernsteinNumber_le_iff.mpr fun r V hV hr ↦ le_gelfandNumber_iff.mpr fun M hM ↦ ?_
  have hnot_disj : ¬ Disjoint V M := fun hdisj ↦ by
    have hinj : Function.Injective (M.mkQ.domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hxV⟩ hxM
      exact Subtype.ext
        (Submodule.disjoint_def.mp hdisj x hxV ((Submodule.Quotient.mk_eq_zero M).mp hxM))
    have hle := (LinearEquiv.ofInjective _ hinj).rank_eq.le.trans ((Submodule.rank_le _).trans hM)
    exact hV.not_ge hle
  rw [Submodule.disjoint_def] at hnot_disj; push Not at hnot_disj
  obtain ⟨x, hxV, hxM, hx0⟩ := hnot_disj
  exact_mod_cast le_of_mul_le_mul_right
    ((hr x hxV).trans ((T ∘L M.subtypeL).le_opNorm ⟨x, hxM⟩)) (norm_pos_iff.mpr hx0)

/-- Rank at most `n` forces `bₙ(T) = 0`. -/
theorem bernsteinNumber_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.bernsteinNumber n = 0 :=
  le_antisymm
    ((T.bernsteinNumber_le_gelfandNumber n).trans_eq (gelfandNumber_eq_zero_of_rank_le hT)) bot_le

/-- Identity normalization of Bernstein numbers on any normed space `E`. -/
@[simp, grind =] theorem bernsteinNumber_id (n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).bernsteinNumber n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  split_ifs with hn
  · exact le_antisymm (((ContinuousLinearMap.id 𝕜 E).bernsteinNumber_le_nnnorm n).trans
      (by exact_mod_cast norm_id_le))
      ((ContinuousLinearMap.id 𝕜 E).le_bernsteinNumber (V := ⊤) (by rwa [rank_top]) (by simp))
  · exact bernsteinNumber_eq_zero_of_rank_domain_le _ (le_of_not_gt hn)

end NormedDomain
end ContinuousLinearMap

universe u
namespace TauCeti.SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- The family of Gelfand numbers on bounded operators between normed spaces over `𝕜`. -/
noncomputable def gelfand : SNumberFamily 𝕜 := fun T ↦ T.gelfandNumber

/-- Evaluation of `TauCeti.SNumbers.gelfand` at `T` and index `n`. -/
@[simp, grind =] theorem gelfand_apply {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (n : ℕ) :
    gelfand T n = T.gelfandNumber n := (rfl)

/-- Over every nontrivially normed field `𝕜`, Gelfand numbers form a strict `s`-number sequence. -/
theorem isStrictSNumberSequence_gelfand : IsStrictSNumberSequence (gelfand (𝕜 := 𝕜)) :=
  .of_normalize_of_lt_rank (fun T ↦ T.gelfandNumber_zero) (fun T ↦ T.antitone_gelfandNumber)
    (fun S T n ↦ S.gelfandNumber_add_le T n) (fun B T A n ↦ B.gelfandNumber_comp_comp_le T A n)
    ContinuousLinearMap.gelfandNumber_eq_zero_of_rank_le
    fun n hn ↦ by simp [ContinuousLinearMap.gelfandNumber_id, hn]

/-- Gelfand numbers satisfy Pietsch's five `s`-number axioms over every nontrivially normed
field. -/
theorem isSNumberSequence_gelfand : IsSNumberSequence (gelfand (𝕜 := 𝕜)) :=
  isStrictSNumberSequence_gelfand.toIsSNumberSequence

end TauCeti.SNumbers
