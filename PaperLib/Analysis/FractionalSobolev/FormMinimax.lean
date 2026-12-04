module

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum

/-!
# Courant--Fischer--Weyl Minimax Bridge for Nonnegative Kato Form Operators

For a closed nonnegative Hermitian sesquilinear form `q : V →L⋆[ℂ] V →L[ℂ] ℂ` with continuous
injective dense-range embedding `ι : V →L[ℂ] H` into an infinite-dimensional complex Hilbert space
`H`, this module bridges the variational Courant--Fischer--Weyl minimax values `formMinimax ι q n`
directly to the negative unit-shifted resolvent `-MagneticSchrodinger.formResolvent ι q ... 1` and
to the unbounded self-adjoint operator `MagneticSchrodinger.formOperator ι q`:

1. **Resolvent essential-spectrum and discrete-spectrum correspondence**:
   relates `A.realNonDiscreteSpectrum` and `A.realDiscreteSpectrum` to
   `(-R).realEssentialSpectrum` and `(-R).realDiscreteSpectrum` via `-(μ + 1)⁻¹`.
2. **Exact Courant--Fischer--Weyl minimax identity (`courantMinimax_neg_formResolvent_eq`)**:
   proves `formMinimax ι q n < μ ↔ courantMinimax (-R) n < -(μ + 1)⁻¹` and
   `courantMinimax (-R) n = -(formMinimax ι q n + 1)⁻¹` below any essential-spectrum lower bound
   `Λ`, using a direct shifted-form Cauchy--Schwarz inequality without requiring `dom(A)`
   approximation.
3. **Existence of discrete eigenvalues, orthonormal eigenfunction extraction, and strict
   monotonicity under `L²`-isometric energy-decreasing maps**:
   establishes `exists_discreteSpectrum_of_form_lt`,
   `exists_orthonormal_eigenfunctions_of_formMinimax_lt`,
   `lt_formEigenvalueCountBelow_iff_formMinimax_lt`, and `formMinimax_strictMono_of_l2Isometry`.

## Main declarations

* `MagneticSchrodinger.formEssentialInf`, `MagneticSchrodinger.formMinimax`,
  `MagneticSchrodinger.formEigenvalueCountBelow`
* `MagneticSchrodinger.formMinimax_zero`, `MagneticSchrodinger.formMinimax_mono_index`,
  `MagneticSchrodinger.formMinimax_nonneg`,
  `MagneticSchrodinger.formMinimax_le_of_finrank_le`,
  `MagneticSchrodinger.formMinimax_and_courantMinimax_lt_of_finrank_le`
* `MagneticSchrodinger.mem_realNonDiscreteSpectrum_formOperator_iff`,
  `MagneticSchrodinger.nonneg_of_mem_realNonDiscreteSpectrum_formOperator`,
  `MagneticSchrodinger.mem_Icc_of_mem_realEssentialSpectrum_neg_formResolvent`,
  `MagneticSchrodinger.neg_inv_le_essentialInf_neg_formResolvent`,
  `MagneticSchrodinger.neg_inv_lt_essentialInf_neg_formResolvent`,
  `MagneticSchrodinger.mem_realDiscreteSpectrum_formOperator_of_neg_formResolvent`
* `MagneticSchrodinger.formMinimax_lt_iff_courantMinimax_lt`,
  `MagneticSchrodinger.courantMinimax_neg_formResolvent_eq`,
  `MagneticSchrodinger.exists_orthonormal_eigenfunctions_of_formMinimax_lt`,
  `MagneticSchrodinger.exists_discreteSpectrum_of_form_lt`,
  `MagneticSchrodinger.lt_formEigenvalueCountBelow_iff_formMinimax_lt`
* `MagneticSchrodinger.formMinimax_strictMono_of_l2Isometry`
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace _root_.LinearPMap NNReal Topology

namespace MagneticSchrodinger

open Filter Set Submodule

/-! ### Part 2: Spectral & Courant--Fischer--Weyl Minimax Bridge for Nonnegative Form Operators -/

section FormMinimaxDefs

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Infimum of the real non-discrete (essential) spectrum of an unbounded operator
`A : H →ₗ.[ℂ] H`. -/
def formEssentialInf (A : H →ₗ.[ℂ] H) : ℝ := sInf A.realNonDiscreteSpectrum

/-- Definitional formula for `formEssentialInf`. -/
theorem formEssentialInf_def (A : H →ₗ.[ℂ] H) :
    formEssentialInf A = sInf A.realNonDiscreteSpectrum := by rfl

/-- The 0-indexed **Courant--Fischer--Weyl variational minimax value** of a sesquilinear form `q`
relative to `ι : V →L[ℂ] H`:
`sup_{dim L ≤ n} inf_{ι v ∈ Lᗮ \ {0}} (q v v).re / ‖ι v‖ ^ 2`. -/
def formMinimax (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ n ∧
    r = sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2}}

/-- Definitional formula for `formMinimax`. -/
theorem formMinimax_def (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (n : ℕ) :
    formMinimax ι q n =
      sSup {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ n ∧
        r = sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2}} := by rfl

/-- At `n = 0`, `formMinimax ι q 0` coincides with `MagneticSchrodinger.formGroundState ι q`. -/
@[simp]
theorem formMinimax_zero (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) :
    formMinimax ι q 0 = MagneticSchrodinger.formGroundState ι q := by
  rw [formMinimax_def, MagneticSchrodinger.formGroundState_def]
  have hset : {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ 0 ∧
      r = sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2}} =
      {sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ t = (q v v).re / ‖ι v‖ ^ 2}} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨L, hL, hdim, hr⟩ ↦ ?_, fun hr ↦ ⟨⊥, inferInstance, by simp, by simp [hr]⟩⟩
    have := hL
    have hbot : L = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    subst hbot; simpa using hr
  rw [hset, csSup_singleton]

private theorem re_form_smul (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (c : ℂ) (v : V) :
    (q (c • v) (c • v)).re = ‖c‖ ^ 2 * (q v v).re := by
  have h1 : q (c • v) (c • v) = (conj c * c) * q v v := by
    simp only [map_smulₛₗ, smul_apply, RingHom.id_apply, smul_eq_mul]; ring
  rw [h1, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem exists_map_mem_orthogonal_ne_zero {ι : V →L[ℂ] H} (hι_dense : DenseRange ι)
    (hH : ¬ FiniteDimensional ℂ H) {L : Submodule ℂ H} [FiniteDimensional ℂ L] :
    ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ := by
  let k := Module.finrank ℂ L
  have hex_li : ∀ m : ℕ, ∃ w : Fin m → V, LinearIndependent ℂ (fun i ↦ ι (w i)) := by
    intro m; induction m with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      set S := Submodule.span ℂ (Set.range fun i ↦ ι (w i))
      have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      have hS_ne_top : S ≠ ⊤ := fun htop ↦ hH <| by
        have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ inferInstance
        exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H))
      have hnot_sub : ¬ (Set.range ι ⊆ (S : Set H)) := fun hsub ↦ hS_ne_top <| SetLike.ext' <|
        Set.eq_univ_of_univ_subset <| hι_dense.closure_eq ▸
          closure_minimal hsub S.isClosed_of_finiteDimensional
      obtain ⟨_, ⟨u, rfl⟩, huS⟩ := Set.not_subset.mp hnot_sub
      refine ⟨Fin.cons u w, ?_⟩
      have hfn : (fun i : Fin (m + 1) ↦ ι (Fin.cons (α := fun _ ↦ V) u w i)) =
          Fin.cons (α := fun _ ↦ H) (ι u) (fun i ↦ ι (w i)) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfn]; exact linearIndependent_finCons.mpr ⟨hw, huS⟩
  obtain ⟨w, hw_li⟩ := hex_li (k + 1)
  let b := Module.finBasis ℂ L
  let φ : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun c j ↦ ∑ i, c i * ⟪(b j : H), ι (w i)⟫_ℂ
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank ℂ (Fin (k + 1) → ℂ) = k + 1 := by simp
    have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ k := (Submodule.finrank_le _).trans (by simp)
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let v : V := ∑ i, c i • w i
  have hιv : ι v = ∑ i, c i • ι (w i) := by simp [v]
  refine ⟨v, fun hsum ↦ hc0 (funext (Fintype.linearIndependent_iff.mp hw_li c (hιv ▸ hsum))),
    (Submodule.mem_orthogonal L (ι v)).mpr fun y hyL ↦ ?_⟩
  have hy_eq : y = ∑ j, b.repr ⟨y, hyL⟩ j • (b j : H) := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg L.subtype (b.sum_repr ⟨y, hyL⟩).symm
  rw [hy_eq, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj0 : ∑ i, c i * ⟪(b j : H), ι (w i)⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) j
  rw [inner_smul_left, hιv, inner_sum]
  simp only [inner_smul_right]; rw [hj0, mul_zero]

private theorem exists_mem_subspace_orthogonal_ne_zero {ι : V →L[ℂ] H}
    {W : Submodule ℂ V} [FiniteDimensional ℂ W] {L : Submodule ℂ H} [FiniteDimensional ℂ L]
    (hdim : Module.finrank ℂ L < Module.finrank ℂ W) :
    ∃ u : W, u ≠ 0 ∧ ι u.1 ∈ Lᗮ := by
  let bL := Module.finBasis ℂ L
  let ψ : W →ₗ[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    { toFun := fun u j ↦ ⟪(bL j : H), ι u.1⟫_ℂ
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ψ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrg : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ L :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨u₀, hu₀_ne, (Submodule.mem_orthogonal L (ι u₀.1)).mpr fun y hyL ↦ ?_⟩
  have hy_eq : y = ∑ j, bL.repr ⟨y, hyL⟩ j • (bL j : H) := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg L.subtype (bL.sum_repr ⟨y, hyL⟩).symm
  rw [hy_eq, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj0 : ⟪(bL j : H), ι u₀.1⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hu₀_ker) j
  rw [inner_smul_left, hj0, mul_zero]

private theorem bddBelow_formSubspaceSet {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re) (L : Submodule ℂ H) :
    BddBelow {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ L ∧ t = (q v v).re / ‖ι v‖ ^ 2} :=
  ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact div_nonneg (hq_nonneg v) (sq_nonneg _)⟩

private theorem nonempty_formMinimaxSet (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (n : ℕ) :
    {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ n ∧
      r = sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2}}.Nonempty :=
  ⟨_, ⊥, inferInstance, by simp, rfl⟩

private theorem bddAbove_formMinimaxSet {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_dense : DenseRange ι) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hH : ¬ FiniteDimensional ℂ H) (n : ℕ) :
    BddAbove {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ n ∧
      r = sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2}} := by
  have hex_li : ∀ m : ℕ, ∃ w : Fin m → V, LinearIndependent ℂ (fun i ↦ ι (w i)) := by
    intro m; induction m with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      set S := Submodule.span ℂ (Set.range fun i ↦ ι (w i))
      have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      obtain ⟨u, hu_ne, hu_orth⟩ := exists_map_mem_orthogonal_ne_zero hι_dense hH (L := S)
      refine ⟨Fin.cons u w, ?_⟩
      have hfn : (fun i : Fin (m + 1) ↦ ι (Fin.cons (α := fun _ ↦ V) u w i)) =
          Fin.cons (α := fun _ ↦ H) (ι u) (fun i ↦ ι (w i)) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfn]
      exact linearIndependent_finCons.mpr ⟨hw, fun huS ↦ hu_ne <|
        inner_self_eq_zero.mp ((Submodule.mem_orthogonal S (ι u)).mp hu_orth (ι u) huS)⟩
  obtain ⟨w, hw_li⟩ := hex_li (n + 1)
  set W : Submodule ℂ V := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have hW_dim : Module.finrank ℂ W = n + 1 := by
    rw [finrank_span_eq_card (hw_li.of_comp ι.toLinearMap), Fintype.card_fin]
  have hι_inj_W : ∀ u ∈ W, ι u = 0 → u = 0 := fun u hu h0 ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    simp [funext (Fintype.linearIndependent_iff.mp hw_li c (by simpa using h0))]
  have h0_ne : w 0 ≠ 0 := fun h ↦ hw_li.ne_zero 0 (by simp [h])
  have hS_ne : (Metric.sphere (0 : W) 1).Nonempty := by
    refine ⟨⟨((‖w 0‖⁻¹ : ℝ) : ℂ) • w 0, W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖w 0‖⁻¹ : ℝ) : ℂ) • w 0‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0_ne)]
  obtain ⟨u_min, hu_minS, hu_min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn hS_ne
    ((continuous_norm.comp (ι.continuous.comp continuous_subtype_val)).pow 2).continuousOn
  have hu_min_ne : (u_min : V) ≠ 0 := fun h0 ↦ by
    have h1 : ‖(u_min : V)‖ = 1 := by simpa using hu_minS
    rw [h0, norm_zero] at h1; norm_num at h1
  have hden_pos : 0 < ‖ι u_min.1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu_min_ne (hι_inj_W u_min.1 u_min.2 h0))
  refine ⟨‖q‖ / ‖ι u_min.1‖ ^ 2, ?_⟩
  rintro _ ⟨L, hL, hL_dim, rfl⟩
  have := hL
  obtain ⟨u₀, hu₀_ne, hu₀_orth⟩ := exists_mem_subspace_orthogonal_ne_zero (ι := ι)
    (W := W) (L := L) (by omega)
  have hu₀V_ne : (u₀ : V) ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  let u₁ : W := ((‖(u₀ : V)‖⁻¹ : ℝ) : ℂ) • u₀
  have hu₁S : u₁ ∈ Metric.sphere (0 : W) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖(u₀ : V)‖⁻¹ : ℝ) : ℂ) • (u₀ : V)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀V_ne)]
  have hu₁_orth : ι u₁.1 ∈ Lᗮ := by
    change ι (((‖(u₀ : V)‖⁻¹ : ℝ) : ℂ) • u₀.1) ∈ Lᗮ
    rw [map_smul]; exact Lᗮ.smul_mem _ hu₀_orth
  have hu₁_ι_ne : ι u₁.1 ≠ 0 := fun h0 ↦ by
    have h1 : ‖u₁.1‖ = 1 := by simpa using hu₁S
    rw [hι_inj_W u₁.1 u₁.2 h0, norm_zero] at h1; norm_num at h1
  have hnum_le : (q u₁.1 u₁.1).re ≤ ‖q‖ := by
    have h1 : ‖u₁.1‖ = 1 := by simpa using hu₁S
    calc (q u₁.1 u₁.1).re ≤ ‖q u₁.1 u₁.1‖ := Complex.re_le_norm _
      _ ≤ ‖q u₁.1‖ * ‖u₁.1‖ := (q u₁.1).le_opNorm u₁.1
      _ ≤ (‖q‖ * ‖u₁.1‖) * ‖u₁.1‖ := by gcongr; exact q.le_opNorm u₁.1
      _ = ‖q‖ := by rw [h1]; ring
  exact (csInf_le (bddBelow_formSubspaceSet hq_nonneg Lᗮ) ⟨u₁.1, hu₁_ι_ne, hu₁_orth, rfl⟩).trans
    ((div_le_div_of_nonneg_left (hq_nonneg u₁.1) hden_pos (hu_min hu₁S)).trans
      (div_le_div_of_nonneg_right hnum_le hden_pos.le))

/-- `formMinimax ι q` is monotone in the index `n` on any infinite-dimensional space `H`. -/
theorem formMinimax_mono_index {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_dense : DenseRange ι) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hH : ¬ FiniteDimensional ℂ H) : Monotone (formMinimax ι q) :=
  fun m n hmn ↦ csSup_le_csSup (bddAbove_formMinimaxSet hι_dense hq_nonneg hH n)
    (nonempty_formMinimaxSet ι q m) fun _ ⟨L, hL, hdim, hr⟩ ↦ ⟨L, hL, hdim.trans hmn, hr⟩

/-- `formMinimax ι q n` is nonnegative for every `n`. -/
theorem formMinimax_nonneg {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_dense : DenseRange ι) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hH : ¬ FiniteDimensional ℂ H) (n : ℕ) : 0 ≤ formMinimax ι q n := by
  have h0 : 0 ≤ formMinimax ι q 0 := by
    rw [formMinimax_zero]
    obtain ⟨v₀, hv₀, -⟩ := exists_map_mem_orthogonal_ne_zero hι_dense hH (L := ⊥)
    exact MagneticSchrodinger.le_formGroundState_of_forall_mul_le ⟨v₀, hv₀⟩ fun u ↦ by
      simpa using hq_nonneg u
  exact h0.trans (formMinimax_mono_index hι_dense hq_nonneg hH (Nat.zero_le n))

/-- **Glazman trial-subspace upper bound for `formMinimax`**: if `W : Submodule ℂ V` is
finite-dimensional with `n + 1 ≤ Module.finrank ℂ W` and `(q v v).re ≤ μ * ‖ι v‖ ^ 2` for all
`v ∈ W`, then `formMinimax ι q n ≤ μ`. -/
theorem formMinimax_le_of_finrank_le {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    {W : Submodule ℂ V} (hW : FiniteDimensional ℂ W) {n : ℕ}
    (hdim : n + 1 ≤ Module.finrank ℂ W) {μ : ℝ}
    (hμ : ∀ v ∈ W, (q v v).re ≤ μ * ‖ι v‖ ^ 2) :
    formMinimax ι q n ≤ μ := by
  have := hW; rw [formMinimax_def]
  refine csSup_le (nonempty_formMinimaxSet ι q n) ?_
  rintro _ ⟨L, hL, hL_dim, rfl⟩
  have := hL
  obtain ⟨u₀, hu₀_ne, hu₀_orth⟩ := exists_mem_subspace_orthogonal_ne_zero (ι := ι)
    (W := W) (L := L) (by omega)
  have hu₀_ι_ne : ι u₀.1 ≠ 0 := fun h0 ↦ hu₀_ne (Subtype.ext (hι_inj (h0.trans (map_zero ι).symm)))
  exact (csInf_le (bddBelow_formSubspaceSet hq_nonneg Lᗮ) ⟨u₀.1, hu₀_ι_ne, hu₀_orth, rfl⟩).trans
    ((div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu₀_ι_ne))).mpr (hμ u₀.1 u₀.2))

end FormMinimaxDefs

section FormMinimaxBridge

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Total geometric multiplicity (in `ℕ∞`) of discrete eigenvalues of a nonnegative Kato form
operator strictly below the bottom of its essential spectrum, defined via `-formResolvent`. -/
def formEigenvalueCountBelow (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hq_shift : ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ (q u u).re + ‖ι u‖ ^ 2) : ℕ∞ :=
  ContinuousLinearMap.eigenvalueCountBelow
    (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one)
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg

/-- Definitional formula for `formEigenvalueCountBelow`. -/
theorem formEigenvalueCountBelow_def (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hq_shift : ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ (q u u).re + ‖ι u‖ ^ 2) :
    formEigenvalueCountBelow ι q hq_herm hq_nonneg hq_shift =
      ContinuousLinearMap.eigenvalueCountBelow
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one)
        (MagneticSchrodinger.formResolvent_isSelfAdjoint
          hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg := by rfl

section GeneralFormResolventBridge

variable {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
  (hq_shift : ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ (q u u).re + ‖ι u‖ ^ 2)

omit [CompleteSpace H] in
private theorem subInv_neg_one_formOperator :
    (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).subInv (-1 : ℂ) =
      MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one := by
  have hres := MagneticSchrodinger.isResolventAt_neg_formResolvent hq_herm hq_nonneg hq_shift
    1 zero_lt_one hι_inj hι_dense
  have hres' : LinearPMap.IsResolventAt (MagneticSchrodinger.formOperator ι q hι_inj hι_dense)
      (-1 : ℂ)
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) := by
    simpa only [Complex.ofReal_one] using hres
  rw [LinearPMap.subInv_eq_neg_resolvent hres'.mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt hres', neg_neg]

omit [CompleteSpace H] in
private theorem norm_sq_sq_le_shifted_mul_resolvent (v : V) :
    (‖ι v‖ ^ 2) ^ 2 ≤
      ((q v v).re + ‖ι v‖ ^ 2) *
        (⟪MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one (ι v),
          ι v⟫_ℂ).re := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  set RV := MagneticSchrodinger.formResolventV ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  let x : V := RV (ι v)
  have hq1_vx : q v x + ⟪ι v, ι x⟫_ℂ = ⟪ι v, ι v⟫_ℂ := by
    simpa only [Complex.ofReal_one, one_mul] using
      MagneticSchrodinger.apply_formResolventV hq_herm hq_nonneg hq_shift 1 zero_lt_one (ι v) v
  have hq1_xx : q x x + ⟪ι x, ι x⟫_ℂ = ⟪R (ι v), ι v⟫_ℂ := by
    have h := MagneticSchrodinger.apply_formResolventV hq_herm hq_nonneg hq_shift
      1 zero_lt_one (ι v) x
    rw [Complex.ofReal_one, one_mul] at h
    exact h
  let a : ℝ := (q v v).re + ‖ι v‖ ^ 2
  let b : ℝ := (q v x + ⟪ι v, ι x⟫_ℂ).re
  let c : ℝ := (q x x).re + ‖ι x‖ ^ 2
  have hb_eq : b = ‖ι v‖ ^ 2 := by
    change (q v x + ⟪ι v, ι x⟫_ℂ).re = ‖ι v‖ ^ 2
    rw [hq1_vx]
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι v)).symm
  have hc_eq : c = (⟪R (ι v), ι v⟫_ℂ).re := by
    have := congrArg Complex.re hq1_xx
    rw [Complex.add_re] at this
    have hxx : (⟪ι x, ι x⟫_ℂ).re = ‖ι x‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι x)).symm
    rwa [hxx] at this
  have hquad : ∀ t : ℝ, 0 ≤ c * (t * t) + 2 * b * t + a := fun t ↦ by
    have h1 := hq_nonneg (v + (t : ℂ) • x)
    have h2 : 0 ≤ ‖ι (v + (t : ℂ) • x)‖ ^ 2 := sq_nonneg _
    have hexp1 : (q (v + (t : ℂ) • x) (v + (t : ℂ) • x)).re =
        (q v v).re + 2 * t * (q v x).re + t ^ 2 * (q x x).re := by
      have hsym : (q x v).re = (q v x).re := by rw [← hq_herm v x, Complex.conj_re]
      have hcalc : q (v + (t : ℂ) • x) (v + (t : ℂ) • x) =
          q v v + (t : ℂ) * (q v x + q x v) + ((t : ℂ) * (t : ℂ)) * q x x := by
        simp only [map_add, add_apply, map_smulₛₗ, smul_apply, RingHom.id_apply,
          Complex.conj_ofReal, smul_eq_mul]; ring
      rw [hcalc, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, hsym,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    have hexp2 : ‖ι (v + (t : ℂ) • x)‖ ^ 2 =
        ‖ι v‖ ^ 2 + 2 * t * (⟪ι v, ι x⟫_ℂ).re + t ^ 2 * ‖ι x‖ ^ 2 := by
      have hvv : (⟪ι v, ι v⟫_ℂ).re = ‖ι v‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι v)).symm
      have hxx : (⟪ι x, ι x⟫_ℂ).re = ‖ι x‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι x)).symm
      have hsym : (⟪ι x, ι v⟫_ℂ).re = (⟪ι v, ι x⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hlhs : (⟪ι (v + (t : ℂ) • x), ι (v + (t : ℂ) • x)⟫_ℂ).re =
          ‖ι (v + (t : ℂ) • x)‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι (v + (t : ℂ) • x))).symm
      rw [← hlhs, map_add, map_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, hsym, hvv, hxx]; ring
    have hsum := add_nonneg h1 h2
    rw [hexp1, hexp2] at hsum
    have hb' : b = (q v x).re + (⟪ι v, ι x⟫_ℂ).re := Complex.add_re _ _
    rw [hb']; dsimp [a, c]; linarith
  have hd := discrim_le_zero hquad
  rw [discrim, hb_eq, hc_eq] at hd; dsimp [a] at hd; nlinarith

omit [CompleteSpace V] [CompleteSpace H] in
private theorem orthonormal_quadratic_eval {m : ℕ} {u : Fin m → V}
    (hu_orth : Orthonormal ℂ (fun i ↦ ι (u i))) {lam : Fin m → ℝ}
    (hu_weak : ∀ i : Fin m, ∀ w : V, q w (u i) = (lam i : ℂ) * ⟪ι w, ι (u i)⟫_ℂ)
    (c : Fin m → ℂ) :
    ‖ι (∑ i, c i • u i)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 ∧
      (q (∑ i, c i • u i) (∑ j, c j • u j)).re = ∑ i, ‖c i‖ ^ 2 * lam i := by
  have hι_sum : ι (∑ i, c i • u i) = ∑ i, c i • ι (u i) := by simp [map_sum, map_smul]
  have hnorm_sq : ‖ι (∑ i, c i • u i)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    rw [hι_sum]
    have hinner : (⟪∑ i, c i • ι (u i), ∑ j, c j • ι (u j)⟫_ℂ).re = ∑ i, ‖c i‖ ^ 2 := by
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ⟪ι (u i), ι (u i)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu_orth.1 i]; norm_num
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right, hu_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), inner_smul_left, inner_smul_right, h1, mul_one,
        RCLike.conj_mul]
      norm_cast
    rw [← hinner]
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i, c i • ι (u i)))
  refine ⟨hnorm_sq, ?_⟩
  have hq_sum : q (∑ i, c i • u i) (∑ j, c j • u j) =
      ∑ j, c j * ((lam j : ℂ) * ⟪∑ i, c i • ι (u i), ι (u j)⟫_ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hu_weak j, hι_sum]
  rw [hq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ⟪ι (u j), ι (u j)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_orth.1 j]; norm_num
  have hinner_j : ⟪∑ i, c i • ι (u i), ι (u j)⟫_ℂ = conj (c j) := by
    rw [sum_inner, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [inner_smul_left, hu_orth.2 hij, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), inner_smul_left, h1, mul_one]
  rw [hinner_j, show c j * ((lam j : ℂ) * conj (c j)) =
    (lam j : ℂ) * (conj (c j) * c j) by ring, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Exact resolvent spectral mapping for the real non-discrete spectrum of `formOperator`:
`μ ∈ A.realNonDiscreteSpectrum ↔ μ ≠ -1 ∧ -(μ + 1)⁻¹ ∈ realEssentialSpectrum (-R)`. -/
theorem mem_realNonDiscreteSpectrum_formOperator_iff (μ : ℝ) :
    μ ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum ↔
      μ ≠ -1 ∧
        -(μ + 1)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum
          (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) := by
  have hA := MagneticSchrodinger.isSelfAdjoint_formOperator hι_inj hι_dense hq_herm hq_nonneg
    hq_shift
  have hres : (-1 : ℂ) ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).resolventSet := by
    simpa only [Complex.ofReal_one] using
      (MagneticSchrodinger.isResolventAt_neg_formResolvent hq_herm hq_nonneg hq_shift
        1 zero_lt_one hι_inj hι_dense).mem_resolventSet
  rw [LinearPMap.mem_realNonDiscreteSpectrum_iff,
    hA.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_subInv hres,
    subInv_neg_one_formOperator hι_inj hι_dense hq_herm hq_nonneg hq_shift,
    ContinuousLinearMap.mem_realEssentialSpectrum_iff,
    ContinuousLinearMap.essentialSpectrum_neg]
  have hcast : ((μ : ℂ) - (-1 : ℂ))⁻¹ = (((μ + 1)⁻¹ : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_inv]
  rw [hcast]
  refine ⟨fun ⟨hne, hess⟩ ↦ ⟨fun h ↦ hne (by subst h; norm_num), _, hess,
    by rw [← Complex.ofReal_neg]⟩, fun ⟨hne, w, hw, hw_eq⟩ ↦ ⟨fun h ↦
      hne (Complex.ofReal_injective (by simpa using h)), ?_⟩⟩
  have hw' : w = (((μ + 1)⁻¹ : ℝ) : ℂ) := by
    have := congrArg Neg.neg hw_eq; simpa [← Complex.ofReal_neg] using this
  rwa [← hw']

include hq_herm hq_nonneg hq_shift in
/-- Every element of `realNonDiscreteSpectrum` of a nonnegative `formOperator` is nonnegative. -/
theorem nonneg_of_mem_realNonDiscreteSpectrum_formOperator {μ : ℝ}
    (hμ : μ ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum) :
    0 ≤ μ :=
  (MagneticSchrodinger.isSelfAdjoint_formOperator hι_inj hι_dense hq_herm hq_nonneg
    hq_shift).hasLowerBound_imp_bddBelow_realSpectrum
    (MagneticSchrodinger.formOperator_nonneg hι_inj hι_dense hq_nonneg) μ
    (LinearPMap.nonDiscreteSpectrum_subset_spectrum _ hμ)

/-- Every element of `realEssentialSpectrum (-R)` lies in `[-1, 0]`. -/
theorem mem_Icc_of_mem_realEssentialSpectrum_neg_formResolvent {ν : ℝ}
    (hν : ν ∈ ContinuousLinearMap.realEssentialSpectrum
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one)) :
    -1 ≤ ν ∧ ν ≤ 0 := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hR_sa := MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift
    1 zero_lt_one
  have hR_pos := MagneticSchrodinger.formResolvent_isPositive hq_herm hq_nonneg hq_shift
    1 zero_lt_one
  have hR_norm : ‖R‖ ≤ 1 := by
    simpa using MagneticSchrodinger.norm_formResolvent_le hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have : Nontrivial H := by
    by_contra hsub
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
    have : FiniteDimensional ℂ H := inferInstance
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at hν
    exact hν
  have hspec : ν ∈ ContinuousLinearMap.realSpectrum (-R) :=
    ContinuousLinearMap.realEssentialSpectrum_subset_realSpectrum _ hν
  have hlo : -1 ≤ ContinuousLinearMap.rayleighInf (-R) := by
    refine ContinuousLinearMap.le_rayleighInf_of_forall_re_inner_le (-R) fun x hx ↦ ?_
    rw [neg_apply, inner_neg_left, Complex.neg_re]
    have hbd : (⟪R x, x⟫_ℂ).re ≤ 1 :=
      calc (⟪R x, x⟫_ℂ).re ≤ ‖⟪R x, x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖R x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖R‖ * ‖x‖) * ‖x‖ := by gcongr; exact R.le_opNorm x
        _ ≤ (1 * 1) * 1 := by rw [hx]; gcongr
        _ = 1 := by ring
    linarith
  have hspec_R : -ν ∈ ContinuousLinearMap.realSpectrum R := by
    rw [ContinuousLinearMap.mem_realSpectrum_iff, spectrum.mem_iff] at hspec ⊢
    intro hu; apply hspec
    have heq : algebraMap ℂ (H →L[ℂ] H) (ν : ℂ) - (-R) =
        -(algebraMap ℂ (H →L[ℂ] H) ((-ν : ℝ) : ℂ) - R) := by rw [Complex.ofReal_neg, map_neg]; abel
    rw [heq]; exact hu.neg
  have hray_R : 0 ≤ ContinuousLinearMap.rayleighInf R :=
    ContinuousLinearMap.le_rayleighInf_of_forall_re_inner_le R fun x _ ↦
      hR_pos.re_inner_nonneg_left x
  exact ⟨hlo.trans ((ContinuousLinearMap.isLeast_realSpectrum_rayleighInf hR_sa.neg).2 hspec),
    by linarith [(ContinuousLinearMap.isLeast_realSpectrum_rayleighInf hR_sa).2 hspec_R]⟩

/-- Essential-threshold bridge: if `-1 < Λ` and every `μ ∈ A.realNonDiscreteSpectrum` satisfies
`Λ ≤ μ`, then on infinite-dimensional `H` we have `-(Λ + 1)⁻¹ ≤ essentialInf (-R)`. -/
theorem neg_inv_le_essentialInf_neg_formResolvent (hH : ¬ FiniteDimensional ℂ H)
    {Λ : ℝ} (hΛ_gt : -1 < Λ)
    (hΛ_ess : ∀ μ ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ μ) :
    -(Λ + 1)⁻¹ ≤ ContinuousLinearMap.essentialInf
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  have hleast := ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hH hT_sa
  set e := ContinuousLinearMap.essentialInf (-R)
  have he_bounds := mem_Icc_of_mem_realEssentialSpectrum_neg_formResolvent
    hq_herm hq_nonneg hq_shift hleast.1
  have hΛ1_pos : 0 < Λ + 1 := by linarith
  rcases he_bounds.2.eq_or_lt with he0 | he_neg
  · rw [he0]; linarith [inv_pos.mpr hΛ1_pos]
  · have hneg_pos : 0 < -e := neg_pos.mpr he_neg
    set μ : ℝ := (-e)⁻¹ - 1
    have hμ_ess : μ ∈
        (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum := by
      rw [mem_realNonDiscreteSpectrum_formOperator_iff hι_inj hι_dense hq_herm hq_nonneg hq_shift]
      refine ⟨by dsimp [μ]; intro h; linarith [inv_pos.mpr hneg_pos], ?_⟩
      have heq : -(μ + 1)⁻¹ = e := by dsimp [μ]; rw [sub_add_cancel, inv_inv, neg_neg]
      rw [heq]; exact hleast.1
    have hle : Λ + 1 ≤ (-e)⁻¹ := by have := hΛ_ess μ hμ_ess; dsimp [μ] at this; linarith
    linarith [(le_inv_comm₀ hneg_pos hΛ1_pos).mpr hle]

/-- Strict essential-threshold bridge: if `-1 < μ < Λ` and every point of
`A.realNonDiscreteSpectrum` is `≥ Λ`, then `-(μ + 1)⁻¹ < essentialInf (-R)`. -/
theorem neg_inv_lt_essentialInf_neg_formResolvent (hH : ¬ FiniteDimensional ℂ H)
    {μ Λ : ℝ} (hμ_gt : -1 < μ) (hμΛ : μ < Λ)
    (hΛ_ess : ∀ ν ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ ν) :
    -(μ + 1)⁻¹ < ContinuousLinearMap.essentialInf
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) :=
  (neg_lt_neg (inv_strictAnti₀ (by linarith) (by linarith))).trans_le
    (neg_inv_le_essentialInf_neg_formResolvent hι_inj hι_dense hq_herm hq_nonneg hq_shift
      hH (hμ_gt.trans hμΛ) hΛ_ess)

omit [CompleteSpace H] in
include hι_inj in
/-- **Strict Glazman trial-subspace upper bound for `formMinimax` and `courantMinimax (-R)`**:
if `W : Submodule ℂ V` is finite-dimensional with `n + 1 ≤ Module.finrank ℂ W` and
`(q v v).re < μ * ‖ι v‖ ^ 2` for all nonzero `v ∈ W`, then `formMinimax ι q n < μ` AND
`courantMinimax (-R) n < -(μ + 1)⁻¹`. -/
theorem formMinimax_and_courantMinimax_lt_of_finrank_le
    {W : Submodule ℂ V} (hW : FiniteDimensional ℂ W) {n : ℕ}
    (hdim : n + 1 ≤ Module.finrank ℂ W) {μ : ℝ}
    (hμ : ∀ v ∈ W, v ≠ 0 → (q v v).re < μ * ‖ι v‖ ^ 2) :
    formMinimax ι q n < μ ∧
      ContinuousLinearMap.courantMinimax
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n <
        -(μ + 1)⁻¹ := by
  have := hW
  have hW_ne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  obtain ⟨u_init, hu_initW, hu_init0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let u_s : W := ⟨((‖u_init‖⁻¹ : ℝ) : ℂ) • u_init, W.smul_mem _ hu_initW⟩
  have hu_s_mem : u_s ∈ Metric.sphere (0 : W) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; change ‖((‖u_init‖⁻¹ : ℝ) : ℂ) • u_init‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_init0)]
  have hι_ne_on_sphere : ∀ u ∈ Metric.sphere (0 : W) 1, ι u.1 ≠ 0 := fun u hu h0 ↦ by
    have h1 : ‖u.1‖ = 1 := by simpa using hu
    rw [hι_inj (h0.trans (map_zero ι).symm), norm_zero] at h1; norm_num at h1
  let f : W → ℝ := fun u ↦ (q u.1 u.1).re / ‖ι u.1‖ ^ 2
  have hf_cont : ContinuousOn f (Metric.sphere (0 : W) 1) :=
    ContinuousOn.div
      (Complex.continuous_re.comp (Continuous.clm_apply
        (q.continuous.comp continuous_subtype_val) continuous_subtype_val)).continuousOn
      ((continuous_norm.comp (ι.continuous.comp continuous_subtype_val)).pow 2).continuousOn
      fun u hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hι_ne_on_sphere u hu))
  obtain ⟨u_max, hu_maxS, hu_max⟩ :=
    (isCompact_sphere (0 : W) 1).exists_isMaxOn ⟨u_s, hu_s_mem⟩ hf_cont
  have hu_max_ne : u_max.1 ≠ 0 := fun h0 ↦ by
    have h1 : ‖u_max.1‖ = 1 := by simpa using hu_maxS
    rw [h0, norm_zero] at h1; norm_num at h1
  have hμ₀_lt : f u_max < μ :=
    (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hι_ne_on_sphere u_max hu_maxS)))).mpr
      (hμ u_max.1 u_max.2 hu_max_ne)
  have hW_μ₀ : ∀ v ∈ W, (q v v).re ≤ f u_max * ‖ι v‖ ^ 2 := fun v hvW ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let r : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
      let u : W := ⟨r • v, W.smul_mem _ hvW⟩
      have huS : u ∈ Metric.sphere (0 : W) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; change ‖r • v‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hιv_ne : ι v ≠ 0 := fun h0 ↦ hv0 (hι_inj (h0.trans (map_zero ι).symm))
      have hle : f u ≤ f u_max := hu_max huS
      have hfu : f u = (q v v).re / ‖ι v‖ ^ 2 := by
        change (q (r • v) (r • v)).re / ‖ι (r • v)‖ ^ 2 = (q v v).re / ‖ι v‖ ^ 2
        have hr_norm : ‖r‖ = ‖v‖⁻¹ := by
          dsimp [r]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
        rw [re_form_smul, map_smul, norm_smul, hr_norm, mul_pow,
          mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hv_pos.ne'))]
      rw [hfu] at hle
      exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hιv_ne))).mp hle
  refine ⟨(formMinimax_le_of_finrank_le hι_inj hq_nonneg hW hdim hW_μ₀).trans_lt hμ₀_lt, ?_⟩
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  let WH : Submodule ℂ H := LinearMap.range (ι.toLinearMap.comp W.subtype)
  have hWH_equiv : W ≃ₗ[ℂ] WH :=
    LinearEquiv.ofInjective (ι.toLinearMap.comp W.subtype)
      (fun u₁ u₂ h ↦ Subtype.ext (hι_inj h))
  refine ContinuousLinearMap.courantMinimax_lt_of_finrank_le (-R)
    (Module.Finite.equiv hWH_equiv) (by rwa [← hWH_equiv.finrank_eq]) fun y hyWH hy0 ↦ ?_
  obtain ⟨⟨v, hvW⟩, rfl⟩ := LinearMap.mem_range.mp hyWH
  change (⟪(-R) (ι v), ι v⟫_ℂ).re < -(μ + 1)⁻¹ * ‖ι v‖ ^ 2
  have hv0 : v ≠ 0 := fun h ↦ hy0 (by simp [h])
  have hιv_pos : 0 < ‖ι v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
  have hcs := norm_sq_sq_le_shifted_mul_resolvent hq_herm hq_nonneg hq_shift v
  have hqv_lt : (q v v).re + ‖ι v‖ ^ 2 < (μ + 1) * ‖ι v‖ ^ 2 := by linarith [hμ v hvW hv0]
  have hR_pos_v : 0 < (⟪R (ι v), ι v⟫_ℂ).re := by
    by_contra hle; push Not at hle
    have : (‖ι v‖ ^ 2) ^ 2 ≤ 0 :=
      hcs.trans (mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hq_nonneg v) hιv_pos.le) hle)
    nlinarith
  have hstrict : (‖ι v‖ ^ 2) ^ 2 < ((μ + 1) * ‖ι v‖ ^ 2) * (⟪R (ι v), ι v⟫_ℂ).re :=
    hcs.trans_lt (mul_lt_mul_of_pos_right hqv_lt hR_pos_v)
  have hμ1_pos : 0 < μ + 1 := by
    have : 0 < (q v v).re + ‖ι v‖ ^ 2 := add_pos_of_nonneg_of_pos (hq_nonneg v) hιv_pos
    nlinarith
  have hdiv : (μ + 1)⁻¹ * ‖ι v‖ ^ 2 < (⟪R (ι v), ι v⟫_ℂ).re := by
    rw [inv_mul_lt_iff₀ hμ1_pos]; nlinarith
  rw [neg_apply, inner_neg_left, Complex.neg_re]; linarith

omit [CompleteSpace H] in
private theorem lift_neg_formResolvent_eigenvector
    {ν : ℝ} (hν_neg : ν < 0) {u : H}
    (hu_eig : (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) u =
      (ν : ℂ) • u) :
    ∃ x : V, ι x = u ∧
      (∀ w : V, q w x = (((-ν)⁻¹ - 1 : ℝ) : ℂ) * ⟪ι w, u⟫_ℂ) ∧
      ∃ hu_dom : u ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).domain,
        MagneticSchrodinger.formOperator ι q hι_inj hι_dense ⟨u, hu_dom⟩ =
          (((-ν)⁻¹ - 1 : ℝ) : ℂ) • u := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  set RV := MagneticSchrodinger.formResolventV ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hpos : 0 < -ν := neg_pos.mpr hν_neg
  have hRu : R u = ((-ν : ℝ) : ℂ) • u := by
    simpa [neg_smul, Complex.ofReal_neg] using congrArg Neg.neg hu_eig
  let c : ℂ := (((-ν)⁻¹ : ℝ) : ℂ)
  let x : V := c • RV u
  have hιx : ι x = u := by
    change ι (c • RV u) = u
    rw [map_smul, show ι (RV u) = R u from rfl, hRu, smul_smul]
    dsimp [c]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  have hweak : ∀ w : V, q w x = (((-ν)⁻¹ - 1 : ℝ) : ℂ) * ⟪ι w, u⟫_ℂ := fun w ↦ by
    have hres := MagneticSchrodinger.apply_formResolventV hq_herm hq_nonneg hq_shift
      1 zero_lt_one u w
    rw [Complex.ofReal_one, one_mul] at hres
    change q w (RV u) + ⟪ι w, R u⟫_ℂ = ⟪ι w, u⟫_ℂ at hres
    rw [hRu, inner_smul_right] at hres
    have hmul := congrArg (c * ·) hres
    have hqx : c * q w (RV u) = q w x := by
      change c * q w (RV u) = q w (c • RV u); rw [map_smul, smul_eq_mul]
    have hc_cancel : c * ((-ν : ℝ) : ℂ) = 1 := by
      dsimp [c]; rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    rw [mul_add, hqx, ← mul_assoc, hc_cancel, one_mul] at hmul
    rw [eq_sub_of_add_eq hmul]; dsimp [c]; push_cast; ring
  have hweak_inner : ∀ w : V, q w x = ⟪ι w, (((-ν)⁻¹ - 1 : ℝ) : ℂ) • u⟫_ℂ := fun w ↦ by
    rw [inner_smul_right]; exact hweak w
  have hu_dom : u ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).domain :=
    ⟨x, hιx, (((-ν)⁻¹ - 1 : ℝ) : ℂ) • u, hweak_inner⟩
  exact ⟨x, hιx, hweak, hu_dom,
    MagneticSchrodinger.formOperator_apply_eq hι_inj hι_dense ⟨u, hu_dom⟩ hιx hweak_inner⟩

/-- Resolvent mapping for discrete eigenvalues: if `ν < 0` belongs to
`realDiscreteSpectrum (-R)`, then `(-ν)⁻¹ - 1 ∈ A.realDiscreteSpectrum`. -/
theorem mem_realDiscreteSpectrum_formOperator_of_neg_formResolvent
    {ν : ℝ} (hν_neg : ν < 0)
    (hν_disc : ν ∈ ContinuousLinearMap.realDiscreteSpectrum
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one)) :
    (-ν)⁻¹ - 1 ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realDiscreteSpectrum := by
  set A := MagneticSchrodinger.formOperator ι q hι_inj hι_dense
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  have := ContinuousLinearMap.nontrivial_ker_of_mem_realDiscreteSpectrum hT_sa hν_disc
  obtain ⟨⟨u, hu_ker⟩, hu0⟩ := exists_ne (0 : ((-R) - (ν : ℂ) • (1 : H →L[ℂ] H)).ker)
  have hu_eig : (-R) u = (ν : ℂ) • u := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hu_ker)
  obtain ⟨_, _, _, hu_dom, hAu⟩ :=
    lift_neg_formResolvent_eigenvector hι_inj hι_dense hq_herm hq_nonneg hq_shift hν_neg hu_eig
  set lam : ℝ := (-ν)⁻¹ - 1
  have hlam_spec : (lam : ℂ) ∈ A.spectrum :=
    A.pointSpectrum_subset_spectrum ⟨⟨u, hu_dom⟩, fun h ↦ hu0 (Subtype.ext h), hAu⟩
  rw [LinearPMap.mem_realDiscreteSpectrum_iff]
  by_contra hnot_disc
  have hlam_ess : lam ∈ A.realNonDiscreteSpectrum := ⟨hlam_spec, hnot_disc⟩
  rw [mem_realNonDiscreteSpectrum_formOperator_iff hι_inj hι_dense hq_herm hq_nonneg hq_shift]
    at hlam_ess
  have heq : -(lam + 1)⁻¹ = ν := by dsimp [lam]; rw [sub_add_cancel, inv_inv, neg_neg]
  rw [heq] at hlam_ess
  have hnot_ess : ν ∉ ContinuousLinearMap.realEssentialSpectrum (-R) := by
    rw [ContinuousLinearMap.realDiscreteSpectrum_eq_sdiff] at hν_disc
    exact hν_disc.2
  exact hnot_ess hlam_ess.2

include hι_inj hι_dense in
private theorem formMinimax_le_of_courantMinimax_lt_essentialInf (hH : ¬ FiniteDimensional ℂ H)
    {n : ℕ}
    (hn : ContinuousLinearMap.courantMinimax
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n <
        ContinuousLinearMap.essentialInf
          (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one)) :
    ContinuousLinearMap.courantMinimax
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n < 0 ∧
      formMinimax ι q n ≤
        (-ContinuousLinearMap.courantMinimax
          (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n)⁻¹ -
          1 := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  have hleast := ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hH hT_sa
  have hν_neg : ContinuousLinearMap.courantMinimax (-R) n < 0 := hn.trans_le
    (mem_Icc_of_mem_realEssentialSpectrum_neg_formResolvent hq_herm hq_nonneg hq_shift hleast.1).2
  refine ⟨hν_neg, ?_⟩
  obtain ⟨e, he_orth, he_eig⟩ :=
    ContinuousLinearMap.exists_orthonormal_eigenvectors_courantMinimax hH hT_sa hn
  have hi_neg : ∀ i : Fin (n + 1), ContinuousLinearMap.courantMinimax (-R) i < 0 := fun i ↦
    (ContinuousLinearMap.courantMinimax_mono_index (-R) (Nat.le_of_lt_succ i.2)).trans_lt hν_neg
  choose x hx_ι hx_weak _ using fun i : Fin (n + 1) ↦
    lift_neg_formResolvent_eigenvector hι_inj hι_dense hq_herm hq_nonneg hq_shift
      (hi_neg i) (he_eig i)
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range x)
  have hx_orth : Orthonormal ℂ (fun i ↦ ι (x i)) := by rwa [funext hx_ι]
  have hx_li : LinearIndependent ℂ x := hx_orth.linearIndependent.of_comp ι.toLinearMap
  have hW_dim : n + 1 ≤ Module.finrank ℂ W := by rw [finrank_span_eq_card hx_li, Fintype.card_fin]
  refine formMinimax_le_of_finrank_le hι_inj hq_nonneg
    (FiniteDimensional.span_of_finite ℂ (Set.finite_range x)) hW_dim fun v hvW ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hvW
  let lam : Fin (n + 1) → ℝ := fun i ↦ (-ContinuousLinearMap.courantMinimax (-R) i)⁻¹ - 1
  have hx_weak' : ∀ i : Fin (n + 1), ∀ w : V, q w (x i) = (lam i : ℂ) * ⟪ι w, ι (x i)⟫_ℂ :=
    fun i w ↦ by rw [hx_ι i]; exact hx_weak i w
  obtain ⟨hnorm_sq, hq_re⟩ := orthonormal_quadratic_eval hx_orth hx_weak' c
  rw [hq_re, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hinv : (-ContinuousLinearMap.courantMinimax (-R) j)⁻¹ ≤
      (-ContinuousLinearMap.courantMinimax (-R) n)⁻¹ :=
    inv_anti₀ (neg_pos.mpr hν_neg)
      (neg_le_neg (ContinuousLinearMap.courantMinimax_mono_index (-R) (Nat.le_of_lt_succ j.2)))
  dsimp [lam]; nlinarith [sq_nonneg ‖c j‖]

include hι_dense in
private theorem le_formMinimax_of_le_courantMinimax (hH : ¬ FiniteDimensional ℂ H)
    {a : ℝ} (ha_gt : -1 < a)
    (ha_ess : -(a + 1)⁻¹ < ContinuousLinearMap.essentialInf
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one))
    {n : ℕ}
    (hle : -(a + 1)⁻¹ ≤ ContinuousLinearMap.courantMinimax
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n) :
    a ≤ formMinimax ι q n := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  set b : ℝ := -(a + 1)⁻¹
  have ha1_pos : 0 < a + 1 := by linarith
  have hdim_le : Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-R) hT_sa b) ≤ n :=
    (ContinuousLinearMap.le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT_sa
      ha_ess n).mp hle
  set L : Submodule ℂ H := ContinuousLinearMap.spectralSubspaceBelow (-R) hT_sa b
  have hL_fd : FiniteDimensional ℂ L :=
    ContinuousLinearMap.finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf hH hT_sa ha_ess
  have hR_bound_orth : ∀ y ∈ Lᗮ, (⟪R y, y⟫_ℂ).re ≤ (a + 1)⁻¹ * ‖y‖ ^ 2 := fun y hy ↦ by
    have hge := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
      (-R) hT_sa b hy
    rw [neg_apply, inner_neg_left, Complex.neg_re] at hge; dsimp [b] at hge; linarith
  obtain ⟨v₀, hv₀_ne, hv₀_orth⟩ := exists_map_mem_orthogonal_ne_zero hι_dense hH (L := L)
  have hinf_ge : a ≤ sInf {t : ℝ | ∃ v : V, ι v ≠ 0 ∧ ι v ∈ Lᗮ ∧ t = (q v v).re / ‖ι v‖ ^ 2} := by
    refine le_csInf ⟨_, v₀, hv₀_ne, hv₀_orth, rfl⟩ ?_
    rintro _ ⟨v, hv_ne, hv_orth, rfl⟩
    have hιv_pos : 0 < ‖ι v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hcs := norm_sq_sq_le_shifted_mul_resolvent hq_herm hq_nonneg hq_shift v
    have hcomb : (‖ι v‖ ^ 2) ^ 2 ≤ ((q v v).re + ‖ι v‖ ^ 2) * ((a + 1)⁻¹ * ‖ι v‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hR_bound_orth (ι v) hv_orth)
        (add_nonneg (hq_nonneg v) hιv_pos.le))
    have h1 : ‖ι v‖ ^ 2 ≤ ((q v v).re + ‖ι v‖ ^ 2) * (a + 1)⁻¹ := by nlinarith
    have h2 : (a + 1) * ‖ι v‖ ^ 2 ≤ (q v v).re + ‖ι v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 ha1_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ ha1_pos.ne', mul_one, mul_comm] at this
    exact (le_div_iff₀ hιv_pos).mpr (by linarith)
  rw [formMinimax_def]
  exact hinf_ge.trans (le_csSup (bddAbove_formMinimaxSet hι_dense hq_nonneg hH n)
    ⟨L, hL_fd, hdim_le, rfl⟩)

include hι_inj hι_dense in
/-- **Exact Courant--Fischer--Weyl threshold equivalence**: for `-1 < μ` with
`-(μ + 1)⁻¹ < essentialInf (-R)`,
`formMinimax ι q n < μ ↔ courantMinimax (-R) n < -(μ + 1)⁻¹`. -/
theorem formMinimax_lt_iff_courantMinimax_lt (hH : ¬ FiniteDimensional ℂ H)
    {μ : ℝ} (hμ_gt : -1 < μ)
    (hμ_ess : -(μ + 1)⁻¹ < ContinuousLinearMap.essentialInf
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one))
    (n : ℕ) :
    formMinimax ι q n < μ ↔
      ContinuousLinearMap.courantMinimax
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n <
        -(μ + 1)⁻¹ := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hμ1_pos : 0 < μ + 1 := by linarith
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    let μ' : ℝ := (max (-1) (formMinimax ι q n) + μ) / 2
    have hμ'_gt : -1 < μ' := by dsimp [μ']; linarith [le_max_left (-1) (formMinimax ι q n)]
    have hμ'_lt_μ : μ' < μ := by dsimp [μ']; linarith [max_lt hμ_gt hlt]
    have hμ'_gt_fm : formMinimax ι q n < μ' := by
      dsimp [μ']; linarith [le_max_right (-1) (formMinimax ι q n)]
    have hinv_lt : -(μ' + 1)⁻¹ < -(μ + 1)⁻¹ :=
      neg_lt_neg (inv_strictAnti₀ (by linarith) (by linarith))
    have hle_fm := le_formMinimax_of_le_courantMinimax hι_dense hq_herm hq_nonneg hq_shift
      hH hμ'_gt (hinv_lt.trans hμ_ess) (hinv_lt.le.trans hge)
    linarith
  · intro hlt
    have hlt_ess := hlt.trans hμ_ess
    have hres := formMinimax_le_of_courantMinimax_lt_essentialInf
      hι_inj hι_dense hq_herm hq_nonneg hq_shift hH hlt_ess
    have hpos_ν : 0 < -ContinuousLinearMap.courantMinimax (-R) n := neg_pos.mpr hres.1
    have h1 : (μ + 1)⁻¹ < -ContinuousLinearMap.courantMinimax (-R) n := by linarith
    have h2 : (-ContinuousLinearMap.courantMinimax (-R) n)⁻¹ < μ + 1 :=
      (inv_lt_comm₀ hpos_ν hμ1_pos).mpr h1
    linarith [hres.2]

/-- **Exact Courant--Fischer--Weyl resolvent identity below the essential threshold**:
if every `ν ∈ A.realNonDiscreteSpectrum` satisfies `Λ ≤ ν` and `formMinimax ι q n < Λ`,
then `courantMinimax (-R) n = -(formMinimax ι q n + 1)⁻¹` and
`courantMinimax (-R) n < essentialInf (-R)`. -/
theorem courantMinimax_neg_formResolvent_eq (hH : ¬ FiniteDimensional ℂ H)
    {Λ : ℝ}
    (hΛ_ess : ∀ ν ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ ν)
    {n : ℕ} (hn : formMinimax ι q n < Λ) :
    ContinuousLinearMap.courantMinimax
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n =
      -(formMinimax ι q n + 1)⁻¹ ∧
    ContinuousLinearMap.courantMinimax
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) n <
      ContinuousLinearMap.essentialInf
        (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hfm_nn : 0 ≤ formMinimax ι q n := formMinimax_nonneg hι_dense hq_nonneg hH n
  let mid : ℝ := (formMinimax ι q n + Λ) / 2
  have hmid_gt : -1 < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < Λ := by dsimp [mid]; linarith
  have hfm_lt_mid : formMinimax ι q n < mid := by dsimp [mid]; linarith
  have hmid_ess := neg_inv_lt_essentialInf_neg_formResolvent hι_inj hι_dense hq_herm hq_nonneg
    hq_shift hH hmid_gt hmid_lt hΛ_ess
  have hcm_lt_mid : ContinuousLinearMap.courantMinimax (-R) n < -(mid + 1)⁻¹ :=
    (formMinimax_lt_iff_courantMinimax_lt hι_inj hι_dense hq_herm hq_nonneg hq_shift
      hH hmid_gt hmid_ess n).mp hfm_lt_mid
  have hcm_lt_ess : ContinuousLinearMap.courantMinimax (-R) n <
      ContinuousLinearMap.essentialInf (-R) := hcm_lt_mid.trans hmid_ess
  have hres := formMinimax_le_of_courantMinimax_lt_essentialInf
    hι_inj hι_dense hq_herm hq_nonneg hq_shift hH hcm_lt_ess
  have hpos_ν : 0 < -ContinuousLinearMap.courantMinimax (-R) n := neg_pos.mpr hres.1
  have hpos_fm1 : 0 < formMinimax ι q n + 1 := by linarith
  refine ⟨le_antisymm ?_ ?_, hcm_lt_ess⟩
  · by_contra hgt; push Not at hgt
    let r : ℝ := (-ContinuousLinearMap.courantMinimax (-R) n)⁻¹ - 1
    have hr_gt_fm : formMinimax ι q n < r := by
      dsimp [r]
      have h1 : -ContinuousLinearMap.courantMinimax (-R) n < (formMinimax ι q n + 1)⁻¹ := by
        linarith
      linarith [(lt_inv_comm₀ hpos_fm1 hpos_ν).mpr h1]
    have hr_lt_mid : r < mid := by
      dsimp [r]
      have hpos_mid1 : 0 < mid + 1 := by linarith
      have h1 : (mid + 1)⁻¹ < -ContinuousLinearMap.courantMinimax (-R) n := by linarith
      linarith [(inv_lt_comm₀ hpos_ν hpos_mid1).mpr h1]
    let μ' : ℝ := (formMinimax ι q n + r) / 2
    have hμ'_gt : -1 < μ' := by dsimp [μ']; linarith
    have hμ'_lt_Λ : μ' < Λ := by dsimp [μ']; linarith
    have hfm_lt_μ' : formMinimax ι q n < μ' := by dsimp [μ']; linarith
    have hμ'_lt_r : μ' < r := by dsimp [μ']; linarith
    have hμ'_ess := neg_inv_lt_essentialInf_neg_formResolvent hι_inj hι_dense hq_herm hq_nonneg
      hq_shift hH hμ'_gt hμ'_lt_Λ hΛ_ess
    have hcm_lt_μ' : ContinuousLinearMap.courantMinimax (-R) n < -(μ' + 1)⁻¹ :=
      (formMinimax_lt_iff_courantMinimax_lt hι_inj hι_dense hq_herm hq_nonneg hq_shift
        hH hμ'_gt hμ'_ess n).mp hfm_lt_μ'
    have hr_inv : -(r + 1)⁻¹ = ContinuousLinearMap.courantMinimax (-R) n := by
      dsimp [r]; rw [sub_add_cancel, inv_inv, neg_neg]
    have hcmp : -(μ' + 1)⁻¹ < -(r + 1)⁻¹ :=
      neg_lt_neg (inv_strictAnti₀ (by linarith) (by linarith))
    linarith
  · have h1 : formMinimax ι q n + 1 ≤ (-ContinuousLinearMap.courantMinimax (-R) n)⁻¹ := by
      linarith [hres.2]
    linarith [(le_inv_comm₀ hpos_ν hpos_fm1).mpr h1]

/-- **Orthonormal eigenfunction extraction and multiplicity count below `Λ`**:
if every `ν ∈ A.realNonDiscreteSpectrum` satisfies `Λ ≤ ν` and
`formMinimax ι q n < Λ`, then `(n : ℕ∞) < formEigenvalueCountBelow ...`,
every `formMinimax ι q i` (`i ≤ n`) belongs to `A.realDiscreteSpectrum` and satisfies
`formMinimax ι q i < Λ`, and there exist `n + 1` `H`-orthonormal eigenfunctions
`u : Fin (n + 1) → V` solving `q w (u i) = (formMinimax ι q i : ℂ) * ⟪ι w, ι (u i)⟫_ℂ`. -/
theorem exists_orthonormal_eigenfunctions_of_formMinimax_lt (hH : ¬ FiniteDimensional ℂ H)
    {Λ : ℝ}
    (hΛ_ess : ∀ ν ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ ν)
    {n : ℕ} (hn : formMinimax ι q n < Λ) :
    ((n : ℕ∞) < formEigenvalueCountBelow ι q hq_herm hq_nonneg hq_shift) ∧
      (∀ i : Fin (n + 1),
        formMinimax ι q i < Λ ∧
        formMinimax ι q i ∈
          (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realDiscreteSpectrum) ∧
      ∃ u : Fin (n + 1) → V,
        Orthonormal ℂ (fun i ↦ ι (u i)) ∧
        ∀ i : Fin (n + 1), ∀ w : V,
          q w (u i) = (formMinimax ι q i : ℂ) * ⟪ι w, ι (u i)⟫_ℂ := by
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  have hi_lt : ∀ i : Fin (n + 1), formMinimax ι q i < Λ := fun i ↦
    (formMinimax_mono_index hι_dense hq_nonneg hH (Nat.le_of_lt_succ i.2)).trans_lt hn
  obtain ⟨_, hcm_lt_ess⟩ :=
    courantMinimax_neg_formResolvent_eq hι_inj hι_dense hq_herm hq_nonneg hq_shift hH hΛ_ess hn
  have hcount : (n : ℕ∞) < formEigenvalueCountBelow ι q hq_herm hq_nonneg hq_shift := by
    rw [formEigenvalueCountBelow_def]
    by_contra hle; push Not at hle
    let a : ℝ := (ContinuousLinearMap.courantMinimax (-R) n +
      ContinuousLinearMap.essentialInf (-R)) / 2
    have ha_lt : a < ContinuousLinearMap.essentialInf (-R) := by dsimp [a]; linarith
    have hdim_lt : n < Module.finrank ℂ
        (ContinuousLinearMap.spectralSubspaceBelow (-R) hT_sa a) :=
      (ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hH hT_sa
        ha_lt n).mp (by dsimp [a]; linarith)
    have hdim_le : Module.finrank ℂ
        (ContinuousLinearMap.spectralSubspaceBelow (-R) hT_sa a) ≤ n :=
      (ContinuousLinearMap.eigenvalueCountBelow_le_iff (-R) hT_sa n).mp hle a ha_lt
    omega
  have hi_eq : ∀ i : Fin (n + 1),
      ContinuousLinearMap.courantMinimax (-R) i = -(formMinimax ι q i + 1)⁻¹ ∧
      ContinuousLinearMap.courantMinimax (-R) i < ContinuousLinearMap.essentialInf (-R) :=
    fun i ↦ courantMinimax_neg_formResolvent_eq hι_inj hι_dense hq_herm hq_nonneg hq_shift
      hH hΛ_ess (hi_lt i)
  have hi_neg : ∀ i : Fin (n + 1), ContinuousLinearMap.courantMinimax (-R) i < 0 := fun i ↦ by
    rw [(hi_eq i).1]
    have := formMinimax_nonneg hι_dense hq_nonneg hH i
    exact neg_neg_of_pos (inv_pos.mpr (by linarith))
  have hi_inv : ∀ i : Fin (n + 1),
      (-ContinuousLinearMap.courantMinimax (-R) i)⁻¹ - 1 = formMinimax ι q i := fun i ↦ by
    rw [(hi_eq i).1, neg_neg, inv_inv, add_sub_cancel_right]
  have hi_disc : ∀ i : Fin (n + 1),
      formMinimax ι q i ∈
        (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realDiscreteSpectrum := fun i ↦ by
    have hc_mem := ContinuousLinearMap.courantMinimax_mem_discreteEigenvaluesBelow hH hT_sa
      (hi_eq i).2
    rw [ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff] at hc_mem
    have hd := mem_realDiscreteSpectrum_formOperator_of_neg_formResolvent
      hι_inj hι_dense hq_herm hq_nonneg hq_shift (hi_neg i) hc_mem.1
    rwa [hi_inv i] at hd
  obtain ⟨e, he_orth, he_eig⟩ :=
    ContinuousLinearMap.exists_orthonormal_eigenvectors_courantMinimax hH hT_sa hcm_lt_ess
  choose u hu_ι hu_weak _ using fun i : Fin (n + 1) ↦
    lift_neg_formResolvent_eigenvector hι_inj hι_dense hq_herm hq_nonneg hq_shift
      (hi_neg i) (he_eig i)
  refine ⟨hcount, fun i ↦ ⟨hi_lt i, hi_disc i⟩, u, by rwa [funext hu_ι], fun i w ↦ ?_⟩
  rw [hu_ι i, ← hi_inv i]; exact hu_weak i w

include hq_herm hq_nonneg hq_shift in
/-- **Existence of discrete spectrum below an essential-spectrum lower bound `Λ`**:
if every `ν ∈ A.realNonDiscreteSpectrum` satisfies `Λ ≤ ν` and there exists `v : V`
with `ι v ≠ 0` and `(q v v).re < Λ * ‖ι v‖ ^ 2`, then `formMinimax ι q 0 < Λ`,
`formMinimax ι q 0 ∈ A.realDiscreteSpectrum`, `A.realDiscreteSpectrum.Nonempty`, and there exists a
normalized ground-state eigenfunction `u₀ : V` (`‖ι u₀‖ = 1`) attaining `formMinimax ι q 0`. -/
theorem exists_discreteSpectrum_of_form_lt (hH : ¬ FiniteDimensional ℂ H)
    {Λ : ℝ}
    (hΛ_ess : ∀ ν ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ ν)
    (hex : ∃ v : V, ι v ≠ 0 ∧ (q v v).re < Λ * ‖ι v‖ ^ 2) :
    formMinimax ι q 0 < Λ ∧
      formMinimax ι q 0 ∈
        (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realDiscreteSpectrum ∧
      (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realDiscreteSpectrum.Nonempty ∧
      ∃ u₀ : V, ‖ι u₀‖ = 1 ∧ (q u₀ u₀).re = formMinimax ι q 0 ∧
        ∀ w : V, q w u₀ = (formMinimax ι q 0 : ℂ) * ⟪ι w, ι u₀⟫_ℂ := by
  obtain ⟨v, hv_ne, hv_lt⟩ := hex
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (by simp [h])
  let W : Submodule ℂ V := ℂ ∙ v
  have hW_dim : 0 + 1 ≤ Module.finrank ℂ W := by rw [finrank_span_singleton hv0]
  have hW_lt : ∀ w ∈ W, w ≠ 0 → (q w w).re < Λ * ‖ι w‖ ^ 2 := fun w hwW hw0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwW
    have hc0 : c ≠ 0 := fun h ↦ hw0 (by simp [h])
    rw [re_form_smul, map_smul, norm_smul, mul_pow]
    exact (mul_lt_mul_of_pos_left hv_lt (sq_pos_of_pos (norm_pos_iff.mpr hc0))).trans_eq (by ring)
  have hfm_lt : formMinimax ι q 0 < Λ :=
    (formMinimax_and_courantMinimax_lt_of_finrank_le hι_inj hq_herm hq_nonneg hq_shift
      inferInstance hW_dim hW_lt).1
  obtain ⟨_, h0_pair, u, hu_orth, hu_weak⟩ :=
    exists_orthonormal_eigenfunctions_of_formMinimax_lt hι_inj hι_dense hq_herm hq_nonneg hq_shift
      hH hΛ_ess hfm_lt
  have hu₀_norm : ‖ι (u 0)‖ = 1 := hu_orth.1 0
  have hu₀_weak : ∀ w : V, q w (u 0) = (formMinimax ι q 0 : ℂ) * ⟪ι w, ι (u 0)⟫_ℂ := hu_weak 0
  have hu₀_energy : (q (u 0) (u 0)).re = formMinimax ι q 0 := by
    have hdiag := congrArg Complex.re (hu₀_weak (u 0))
    rw [Complex.re_ofReal_mul] at hdiag
    have hself : (⟪ι (u 0), ι (u 0)⟫_ℂ).re = 1 := by
      have : (⟪ι (u 0), ι (u 0)⟫_ℂ).re = ‖ι (u 0)‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι (u 0))).symm
      rw [this, hu₀_norm, one_pow]
    rwa [hself, mul_one] at hdiag
  exact ⟨hfm_lt, (h0_pair 0).2, ⟨_, (h0_pair 0).2⟩, u 0, hu₀_norm, hu₀_energy, hu₀_weak⟩

/-- Characterization of `(n : ℕ∞) < formEigenvalueCountBelow` when
`essentialInf (-R) = -(Λ + 1)⁻¹`. -/
theorem lt_formEigenvalueCountBelow_iff_formMinimax_lt (hH : ¬ FiniteDimensional ℂ H)
    {Λ : ℝ} (hΛ_gt : -1 < Λ)
    (hΛ_ess : ∀ ν ∈ (MagneticSchrodinger.formOperator ι q hι_inj hι_dense).realNonDiscreteSpectrum,
      Λ ≤ ν)
    (hess_eq : ContinuousLinearMap.essentialInf
      (-MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one) =
        -(Λ + 1)⁻¹)
    (n : ℕ) :
    (n : ℕ∞) < formEigenvalueCountBelow ι q hq_herm hq_nonneg hq_shift ↔
      formMinimax ι q n < Λ := by
  refine ⟨fun hlt ↦ ?_, fun hfm ↦
    (exists_orthonormal_eigenfunctions_of_formMinimax_lt hι_inj hι_dense hq_herm hq_nonneg
      hq_shift hH hΛ_ess hfm).1⟩
  set R := MagneticSchrodinger.formResolvent ι q hq_herm hq_nonneg hq_shift 1 zero_lt_one
  have hT_sa : IsSelfAdjoint (-R) :=
    (MagneticSchrodinger.formResolvent_isSelfAdjoint hq_herm hq_nonneg hq_shift 1 zero_lt_one).neg
  rw [formEigenvalueCountBelow_def] at hlt
  have hnot_le := not_le.mpr hlt
  rw [ContinuousLinearMap.eigenvalueCountBelow_le_iff] at hnot_le; push Not at hnot_le
  obtain ⟨a, ha_ess, hdim⟩ := hnot_le
  have hcm_lt_a : ContinuousLinearMap.courantMinimax (-R) n < a :=
    (ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hH hT_sa
      ha_ess n).mpr hdim
  have ha_lt_inv : a < -(Λ + 1)⁻¹ := hess_eq ▸ ha_ess
  have ha_neg : a < 0 := ha_lt_inv.trans (neg_neg_of_pos (inv_pos.mpr (by linarith)))
  let μ' : ℝ := (-a)⁻¹ - 1
  have hμ'_gt : -1 < μ' := by dsimp [μ']; linarith [inv_pos.mpr (neg_pos.mpr ha_neg)]
  have hμ'_lt_Λ : μ' < Λ := by
    dsimp [μ']
    have h1 : (Λ + 1)⁻¹ < -a := by linarith
    linarith [(inv_lt_comm₀ (neg_pos.mpr ha_neg) (by linarith)).mpr h1]
  have ha_eq : -(μ' + 1)⁻¹ = a := by dsimp [μ']; rw [sub_add_cancel, inv_inv, neg_neg]
  rw [← ha_eq] at hcm_lt_a ha_ess
  exact ((formMinimax_lt_iff_courantMinimax_lt hι_inj hι_dense hq_herm hq_nonneg hq_shift
    hH hμ'_gt ha_ess n).mpr hcm_lt_a).trans hμ'_lt_Λ

end GeneralFormResolventBridge

section AbstractStrictMonotonicity

variable {V₁ H₁ V₂ H₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Abstract strict eigenvalue monotonicity under an `L²`-isometric energy-decreasing map**:
Suppose `(ι₁, q₁)` and `(ι₂, q₂)` are closed nonnegative Hermitian forms on infinite-dimensional
Hilbert spaces whose non-discrete spectra lie in `[Λ, ∞)` (`0 ≤ Λ`), and `Ψ : V₁ →ₗ[ℂ] V₂`
satisfies `‖ι₂ (Ψ u)‖ = ‖ι₁ u‖` and `(q₂ (Ψ u) (Ψ u)).re < (q₁ u u).re` whenever `‖ι₁ u‖ = 1` and
`(q₁ u u).re < Λ`. If `formMinimax ι₁ q₁ n < Λ`, then `formMinimax ι₂ q₂ j < formMinimax ι₁ q₁ j`
for all `j ≤ n`, `(n : ℕ∞) < formEigenvalueCountBelow ι₂ q₂ ...`, and each `formMinimax ι₂ q₂ j`
(`j ≤ n`) lies in `A₂.realDiscreteSpectrum`. -/
theorem formMinimax_strictMono_of_l2Isometry
    {ι₁ : V₁ →L[ℂ] H₁} {q₁ : V₁ →L⋆[ℂ] V₁ →L[ℂ] ℂ}
    (hι₁_inj : Function.Injective ι₁) (hι₁_dense : DenseRange ι₁)
    (hq₁_herm : ∀ u v : V₁, conj (q₁ u v) = q₁ v u)
    (hq₁_nonneg : ∀ u : V₁, 0 ≤ (q₁ u u).re)
    (hq₁_shift : ∃ α > 0, ∀ u : V₁, α * ‖u‖ ^ 2 ≤ (q₁ u u).re + ‖ι₁ u‖ ^ 2)
    (hH₁ : ¬ FiniteDimensional ℂ H₁)
    {ι₂ : V₂ →L[ℂ] H₂} {q₂ : V₂ →L⋆[ℂ] V₂ →L[ℂ] ℂ}
    (hι₂_inj : Function.Injective ι₂) (hι₂_dense : DenseRange ι₂)
    (hq₂_herm : ∀ u v : V₂, conj (q₂ u v) = q₂ v u)
    (hq₂_nonneg : ∀ u : V₂, 0 ≤ (q₂ u u).re)
    (hq₂_shift : ∃ α > 0, ∀ u : V₂, α * ‖u‖ ^ 2 ≤ (q₂ u u).re + ‖ι₂ u‖ ^ 2)
    (hH₂ : ¬ FiniteDimensional ℂ H₂)
    {Λ : ℝ}
    (hΛ_ess₁ : ∀ ν ∈
      (MagneticSchrodinger.formOperator ι₁ q₁ hι₁_inj hι₁_dense).realNonDiscreteSpectrum, Λ ≤ ν)
    (hΛ_ess₂ : ∀ ν ∈
      (MagneticSchrodinger.formOperator ι₂ q₂ hι₂_inj hι₂_dense).realNonDiscreteSpectrum, Λ ≤ ν)
    (Ψ : V₁ →ₗ[ℂ] V₂)
    (hΨ_iso : ∀ u : V₁, ‖ι₂ (Ψ u)‖ = ‖ι₁ u‖)
    (hΨ_lt : ∀ u : V₁, ‖ι₁ u‖ = 1 → (q₁ u u).re < Λ → (q₂ (Ψ u) (Ψ u)).re < (q₁ u u).re)
    {n : ℕ} (hn : formMinimax ι₁ q₁ n < Λ) :
    (∀ j ≤ n, formMinimax ι₂ q₂ j < formMinimax ι₁ q₁ j) ∧
      ((n : ℕ∞) < formEigenvalueCountBelow ι₂ q₂ hq₂_herm hq₂_nonneg hq₂_shift) ∧
      (∀ j ≤ n, formMinimax ι₂ q₂ j ∈
        (MagneticSchrodinger.formOperator ι₂ q₂ hι₂_inj hι₂_dense).realDiscreteSpectrum) := by
  have hstrict_j : ∀ j ≤ n, formMinimax ι₂ q₂ j < formMinimax ι₁ q₁ j := fun j hj ↦ by
    have hj_lt_Λ : formMinimax ι₁ q₁ j < Λ :=
      (formMinimax_mono_index hι₁_dense hq₁_nonneg hH₁ hj).trans_lt hn
    obtain ⟨-, -, u, hu_orth, hu_weak⟩ :=
      exists_orthonormal_eigenfunctions_of_formMinimax_lt hι₁_inj hι₁_dense hq₁_herm
        hq₁_nonneg hq₁_shift hH₁ hΛ_ess₁ hj_lt_Λ
    let g : Fin (j + 1) → V₂ := fun i ↦ Ψ (u i)
    have hg_li_H : LinearIndependent ℂ (fun i ↦ ι₂ (g i)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hmap : ∑ i, c i • ι₂ (g i) = ι₂ (Ψ (∑ i, c i • u i)) := by simp [g, map_sum, map_smul]
      have hnorm0 : ‖ι₁ (∑ i, c i • u i)‖ = 0 := by rw [← hΨ_iso, ← hmap, hc, norm_zero]
      exact Fintype.linearIndependent_iff.mp hu_orth.linearIndependent c
        (by simpa [map_sum, map_smul] using norm_eq_zero.mp hnorm0)
    let W₂ : Submodule ℂ V₂ := Submodule.span ℂ (Set.range g)
    have hW₂_dim : j + 1 ≤ Module.finrank ℂ W₂ := by
      rw [finrank_span_eq_card (hg_li_H.of_comp ι₂.toLinearMap), Fintype.card_fin]
    refine (formMinimax_and_courantMinimax_lt_of_finrank_le hι₂_inj hq₂_herm hq₂_nonneg hq₂_shift
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range g)) hW₂_dim fun w hwW₂ hw0 ↦ ?_).1
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwW₂
    have hw_eq : ∑ i, c i • g i = Ψ (∑ i, c i • u i) := by simp [g, map_sum, map_smul]
    rw [hw_eq]
    let v : V₁ := ∑ i, c i • u i
    have hv0 : v ≠ 0 := fun h ↦ hw0 (by rw [hw_eq, show ∑ i, c i • u i = v from rfl, h, map_zero])
    have hιv_pos : 0 < ‖ι₁ v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv0 (hι₁_inj (h0.trans (map_zero ι₁).symm))
    let r : ℂ := ((‖ι₁ v‖⁻¹ : ℝ) : ℂ)
    have hr_norm : ‖r‖ = ‖ι₁ v‖⁻¹ := by
      dsimp [r]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hιv_pos.le)]
    let v_unit : V₁ := r • v
    have hv_unit_norm : ‖ι₁ v_unit‖ = 1 := by
      change ‖ι₁ (r • v)‖ = 1; rw [map_smul, norm_smul, hr_norm, inv_mul_cancel₀ hιv_pos.ne']
    obtain ⟨hnorm_sq, hq₁_vv⟩ := orthonormal_quadratic_eval hu_orth hu_weak c
    have hq₁_le : (q₁ v v).re ≤ formMinimax ι₁ q₁ j * ‖ι₁ v‖ ^ 2 := by
      change (q₁ (∑ i, c i • u i) (∑ i, c i • u i)).re ≤
        formMinimax ι₁ q₁ j * ‖ι₁ (∑ i, c i • u i)‖ ^ 2
      rw [hq₁_vv, hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le := formMinimax_mono_index hι₁_dense hq₁_nonneg hH₁ (Nat.le_of_lt_succ i.2)
      nlinarith [sq_nonneg ‖c i‖]
    have hq₁_unit_eq : (q₁ v_unit v_unit).re = ‖ι₁ v‖⁻¹ ^ 2 * (q₁ v v).re := by
      change (q₁ (r • v) (r • v)).re = _; rw [re_form_smul, hr_norm]
    have hq₂_unit_eq : (q₂ (Ψ v_unit) (Ψ v_unit)).re = ‖ι₁ v‖⁻¹ ^ 2 * (q₂ (Ψ v) (Ψ v)).re := by
      change (q₂ (Ψ (r • v)) (Ψ (r • v))).re = _
      rw [Ψ.map_smul, re_form_smul, hr_norm]
    have hq₁_unit_le : (q₁ v_unit v_unit).re ≤ formMinimax ι₁ q₁ j := by
      rw [hq₁_unit_eq]
      have h := mul_le_mul_of_nonneg_left hq₁_le (sq_nonneg ‖ι₁ v‖⁻¹)
      have hrhs : ‖ι₁ v‖⁻¹ ^ 2 * (formMinimax ι₁ q₁ j * ‖ι₁ v‖ ^ 2) = formMinimax ι₁ q₁ j := by
        calc ‖ι₁ v‖⁻¹ ^ 2 * (formMinimax ι₁ q₁ j * ‖ι₁ v‖ ^ 2)
            = formMinimax ι₁ q₁ j * (‖ι₁ v‖⁻¹ * ‖ι₁ v‖) ^ 2 := by ring
          _ = formMinimax ι₁ q₁ j := by rw [inv_mul_cancel₀ hιv_pos.ne', one_pow, mul_one]
      rwa [hrhs] at h
    have hdec := hΨ_lt v_unit hv_unit_norm (hq₁_unit_le.trans_lt hj_lt_Λ)
    rw [hq₂_unit_eq, hq₁_unit_eq] at hdec
    have hdec_scaled : (q₂ (Ψ v) (Ψ v)).re < (q₁ v v).re :=
      lt_of_mul_lt_mul_left hdec (sq_nonneg _)
    rw [hΨ_iso v]
    exact hdec_scaled.trans_le hq₁_le
  obtain ⟨hcount₂, hdisc₂, -⟩ :=
    exists_orthonormal_eigenfunctions_of_formMinimax_lt hι₂_inj hι₂_dense hq₂_herm
      hq₂_nonneg hq₂_shift hH₂ hΛ_ess₂ ((hstrict_j n le_rfl).trans hn)
  exact ⟨hstrict_j, hcount₂, fun j hj ↦ (hdisc₂ ⟨j, Nat.lt_succ_of_le hj⟩).2⟩

end AbstractStrictMonotonicity

end FormMinimaxBridge

end MagneticSchrodinger
