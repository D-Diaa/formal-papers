module

public import PaperLib.Geometry.MetricLieGroup.Milnor

/-!
# Three-Dimensional Non-Unimodular Metric Lie Algebras and the Meeks--Pérez Normal Form

Structure theory, complete Lie-algebra isomorphism classification, exact algebraic Levi-Civita
connection, curvature tensors, and Euler--Arnold geodesic equations for three-dimensional
non-unimodular metric Lie algebras in the Meeks--Pérez normal form.

Every three-dimensional non-unimodular real Lie algebra has a two-dimensional abelian unimodular
kernel $\mathfrak{u} = \ker(\mathrm{tr} \circ \mathrm{ad})$. Up to positive metric rescaling,
every three-dimensional non-unimodular metric Lie algebra admits an orthonormal Meeks--Pérez basis
$(e_0, e_1, e_2)$ with parameters $\alpha, \beta \ge 0$ in which $\mathrm{ad}_{e_2}|_{\mathfrak{u}}$
has matrix
$$L(\alpha, \beta) =
  \begin{pmatrix} 1 + \alpha & -(1 - \alpha)\beta \\ (1 + \alpha)\beta & 1 - \alpha \end{pmatrix}$$
of trace $2$ and determinant $(1 - \alpha^2)(1 + \beta^2)$. For $(\alpha, \beta) \ne (0, 0)$, the
determinant $\det L(\alpha, \beta)$ is a complete Lie-algebra isomorphism invariant.

## Main declarations

* `LieAlgebra.meeksPerezMatrix`, `LieAlgebra.meeksPerezMatrix_trace`,
  `LieAlgebra.meeksPerezMatrix_det`, `LieAlgebra.meeksPerezMatrix_eq_one_iff`.
* `LieAlgebra.IsMeeksPerezBasis`, `LieAlgebra.isMeeksPerezBasis_iff`,
  `LieAlgebra.IsMeeksPerezBasis.traceAd_zero`, `LieAlgebra.IsMeeksPerezBasis.traceAd_one`,
  `LieAlgebra.IsMeeksPerezBasis.traceAd_two`, `LieAlgebra.IsMeeksPerezBasis.not_isUnimodular`.
* `LieAlgebra.finrank_ker_traceAd_eq_two`, `LieAlgebra.isLieAbelian_ker_traceAd`,
  `LieAlgebra.exists_isMeeksPerezBasis_of_not_isUnimodular`,
  `LieAlgebra.exists_isMeeksPerezBasis_of_norm_traceAd_eq_two`.
* `LieAlgebra.IsMeeksPerezBasis.metricLeviCivita_zero_zero` through
  `LieAlgebra.IsMeeksPerezBasis.metricLeviCivita_two_two`,
  `LieAlgebra.IsMeeksPerezBasis.metricSectionalNum_zero_one`,
  `LieAlgebra.IsMeeksPerezBasis.metricSectionalNum_one_two`,
  `LieAlgebra.IsMeeksPerezBasis.metricSectionalNum_two_zero`,
  `LieAlgebra.IsMeeksPerezBasis.metricRicci_eq_zero_of_ne`,
  `LieAlgebra.IsMeeksPerezBasis.metricRicci_zero_zero`,
  `LieAlgebra.IsMeeksPerezBasis.metricRicci_one_one`,
  `LieAlgebra.IsMeeksPerezBasis.metricRicci_two_two`,
  `LieAlgebra.IsMeeksPerezBasis.hasDerivAt_neg_eulerArnoldDrift_iff`.
* `LieAlgebra.MeeksPerez3`, `LieAlgebra.MeeksPerez3.stdBasis`,
  `LieAlgebra.MeeksPerez3.isMeeksPerezBasis`, `LieAlgebra.MeeksPerez3.not_isUnimodular`,
  `LieAlgebra.nonunimodular_lieEquiv_iff_det_eq`,
  `LieAlgebra.not_nonempty_lieEquiv_zero_zero_three_fifths`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### Meeks--Pérez Normal Form Matrix -/

section MeeksPerezMatrix

/-- The $2 \times 2$ Meeks--Pérez normal form matrix
$$L(\alpha, \beta) = \begin{pmatrix} 1 + \alpha & -(1 - \alpha)\beta \\
(1 + \alpha)\beta & 1 - \alpha \end{pmatrix}$$
representing $\mathrm{ad}_{e_2}$ on the unimodular kernel of a 3D non-unimodular metric Lie
algebra. -/
def meeksPerezMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 1 + α
    | 0, 1 => -(1 - α) * β
    | 1, 0 => (1 + α) * β
    | 1, 1 => 1 - α

/-- Definitional unfolding of `LieAlgebra.meeksPerezMatrix`. -/
theorem meeksPerezMatrix_def (α β : ℝ) :
    meeksPerezMatrix α β =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => 1 + α
        | 0, 1 => -(1 - α) * β
        | 1, 0 => (1 + α) * β
        | 1, 1 => 1 - α :=
  rfl

@[simp] theorem meeksPerezMatrix_zero_zero (α β : ℝ) : meeksPerezMatrix α β 0 0 = 1 + α := rfl

@[simp] theorem meeksPerezMatrix_zero_one (α β : ℝ) :
    meeksPerezMatrix α β 0 1 = -(1 - α) * β := rfl

@[simp] theorem meeksPerezMatrix_one_zero (α β : ℝ) :
    meeksPerezMatrix α β 1 0 = (1 + α) * β := rfl

@[simp] theorem meeksPerezMatrix_one_one (α β : ℝ) : meeksPerezMatrix α β 1 1 = 1 - α := rfl

/-- The trace of the Meeks--Pérez matrix is identically $2$. -/
theorem meeksPerezMatrix_trace (α β : ℝ) : Matrix.trace (meeksPerezMatrix α β) = 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, meeksPerezMatrix_zero_zero,
    meeksPerezMatrix_one_one]; ring

/-- The determinant of the Meeks--Pérez matrix is $(1 - \alpha^2)(1 + \beta^2)$. -/
theorem meeksPerezMatrix_det (α β : ℝ) :
    (meeksPerezMatrix α β).det = (1 - α ^ 2) * (1 + β ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [meeksPerezMatrix_zero_zero, meeksPerezMatrix_zero_one, meeksPerezMatrix_one_zero,
    meeksPerezMatrix_one_one]; ring

/-- The Meeks--Pérez matrix equals the identity matrix if and only if $\alpha = 0$ and $\beta = 0$.
-/
theorem meeksPerezMatrix_eq_one_iff (α β : ℝ) :
    meeksPerezMatrix α β = 1 ↔ α = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp only [meeksPerezMatrix_zero_zero, meeksPerezMatrix_one_zero, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
    have hα : α = 0 := by linarith
    exact ⟨hα, by rw [hα] at h10; linarith⟩
  · subst hα; subst hβ; ext i j; fin_cases i <;> fin_cases j <;> simp

end MeeksPerezMatrix

/-! ### Meeks--Pérez Basis Predicate -/

section IsMeeksPerezBasisBasic

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- An orthonormal basis $(e_0, e_1, e_2)$ of a metric Lie algebra is a *Meeks--Pérez basis* with
parameters $(\alpha, \beta)$ if $[e_0, e_1] = 0$,
$[e_1, e_2] = (1 - \alpha)\beta e_0 + (\alpha - 1) e_1$, and
$[e_2, e_0] = (1 + \alpha) e_0 + (1 + \alpha)\beta e_1$. -/
def IsMeeksPerezBasis (e : OrthonormalBasis (Fin 3) ℝ L) (α β : ℝ) : Prop :=
  ⁅e 0, e 1⁆ = 0 ∧
  ⁅e 1, e 2⁆ = ((1 - α) * β) • e 0 + (α - 1) • e 1 ∧
  ⁅e 2, e 0⁆ = (1 + α) • e 0 + ((1 + α) * β) • e 1

/-- Characterization of `LieAlgebra.IsMeeksPerezBasis` by its three bracket relations. -/
@[simp, grind =]
theorem isMeeksPerezBasis_iff (e : OrthonormalBasis (Fin 3) ℝ L) (α β : ℝ) :
    IsMeeksPerezBasis e α β ↔
      ⁅e 0, e 1⁆ = 0 ∧
      ⁅e 1, e 2⁆ = ((1 - α) * β) • e 0 + (α - 1) • e 1 ∧
      ⁅e 2, e 0⁆ = (1 + α) • e 0 + ((1 + α) * β) • e 1 :=
  Iff.rfl

namespace IsMeeksPerezBasis

variable {e : OrthonormalBasis (Fin 3) ℝ L} {α β : ℝ}

theorem lie_zero_one (h : IsMeeksPerezBasis e α β) : ⁅e 0, e 1⁆ = 0 := h.1

theorem lie_one_two (h : IsMeeksPerezBasis e α β) :
    ⁅e 1, e 2⁆ = ((1 - α) * β) • e 0 + (α - 1) • e 1 := h.2.1

theorem lie_two_zero (h : IsMeeksPerezBasis e α β) :
    ⁅e 2, e 0⁆ = (1 + α) • e 0 + ((1 + α) * β) • e 1 := h.2.2

theorem lie_one_zero (h : IsMeeksPerezBasis e α β) : ⁅e 1, e 0⁆ = 0 := by
  rw [← lie_skew, h.lie_zero_one, neg_zero]

theorem lie_two_one (h : IsMeeksPerezBasis e α β) :
    ⁅e 2, e 1⁆ = (-(1 - α) * β) • e 0 + (1 - α) • e 1 := by
  rw [← lie_skew, h.lie_one_two, neg_add, ← neg_smul, ← neg_smul]; congr 2 <;> ring

theorem lie_zero_two (h : IsMeeksPerezBasis e α β) :
    ⁅e 0, e 2⁆ = (-(1 + α)) • e 0 + (-((1 + α) * β)) • e 1 := by
  rw [← lie_skew, h.lie_two_zero, neg_add, ← neg_smul, ← neg_smul]

/-- In a Meeks--Pérez basis, $\mathrm{tr}(\mathrm{ad}_{e_0}) = 0$. -/
theorem traceAd_zero (h : IsMeeksPerezBasis e α β) : traceAd ℝ L (e 0) = 0 := by
  rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
  simp only [ad_apply, lie_self, h.lie_zero_one, h.lie_zero_two, inner_zero_right, inner_add_right,
    real_inner_smul_right, e.inner_eq_ite]; norm_num

/-- In a Meeks--Pérez basis, $\mathrm{tr}(\mathrm{ad}_{e_1}) = 0$. -/
theorem traceAd_one (h : IsMeeksPerezBasis e α β) : traceAd ℝ L (e 1) = 0 := by
  rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
  simp only [ad_apply, lie_self, h.lie_one_zero, h.lie_one_two, inner_zero_right, inner_add_right,
    real_inner_smul_right, e.inner_eq_ite]; norm_num

/-- In a Meeks--Pérez basis, $\mathrm{tr}(\mathrm{ad}_{e_2}) = 2$. -/
theorem traceAd_two (h : IsMeeksPerezBasis e α β) : traceAd ℝ L (e 2) = 2 := by
  rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
  simp only [ad_apply, lie_self, h.lie_two_zero, h.lie_two_one, inner_zero_right, inner_add_right,
    real_inner_smul_right, e.inner_eq_ite]; norm_num

/-- In a Meeks--Pérez basis, $\mathrm{tr}(\mathrm{ad}_x) = 2 \langle e_2, x \rangle$ for every
$x \in L$. -/
theorem traceAd_apply (h : IsMeeksPerezBasis e α β) (x : L) :
    traceAd ℝ L x = 2 * ⟪e 2, x⟫ := by
  conv_lhs => rw [← e.sum_repr' x]
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    h.traceAd_zero, h.traceAd_one, h.traceAd_two]
  simp [mul_comm]

/-- Any metric Lie algebra admitting a Meeks--Pérez basis is non-unimodular. -/
theorem not_isUnimodular (h : IsMeeksPerezBasis e α β) : ¬ IsUnimodular ℝ L := by
  intro hu
  have h0 : traceAd ℝ L (e 2) = 0 := trace_ad_eq_zero ℝ L (e 2)
  rw [h.traceAd_two] at h0; norm_num at h0

/-- In a Meeks--Pérez basis, the operator norm of the adjoint trace functional equals $2$. -/
theorem norm_traceAd_eq_two [FiniteDimensional ℝ L] (h : IsMeeksPerezBasis e α β) :
    ‖(traceAd ℝ L).toContinuousLinearMap‖ = 2 := by
  have hdual : (traceAd ℝ L).toContinuousLinearMap =
      InnerProductSpace.toDual ℝ L ((2 : ℝ) • e 2) := by
    ext x
    rw [LinearMap.coe_toContinuousLinearMap', InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, h.traceAd_apply]
  rw [hdual, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num),
    e.orthonormal.1 2, mul_one]

end IsMeeksPerezBasis

end IsMeeksPerezBasisBasic

/-! ### Structure Theorem for 3D Non-Unimodular Metric Lie Algebras -/

section UnimodularKernel

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The unimodular kernel $\mathfrak{u} = \ker(\mathrm{tr} \circ \mathrm{ad})$ of any
three-dimensional non-unimodular real Lie algebra has dimension $2$. -/
theorem finrank_ker_traceAd_eq_two (hdim : Module.finrank ℝ L = 3)
    (hnu : ¬ IsUnimodular ℝ L) :
    Module.finrank ℝ (LinearMap.ker (traceAd ℝ L)) = 2 := by
  have hz_ex : ∃ z : L, traceAd ℝ L z ≠ 0 := by
    by_contra hall; push Not at hall; exact hnu ((isUnimodular_iff ℝ L).mpr hall)
  obtain ⟨z, hz⟩ := hz_ex
  have hrange : LinearMap.range (traceAd ℝ L) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ ⟨(r / traceAd ℝ L z) • z, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (traceAd ℝ L)
  rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
  omega

/-- The unimodular kernel $\mathfrak{u} = \ker(\mathrm{tr} \circ \mathrm{ad})$ of any
three-dimensional non-unimodular real Lie algebra is abelian: $[x, y] = 0$ for all
$x, y \in \mathfrak{u}$. -/
theorem isLieAbelian_ker_traceAd (hdim : Module.finrank ℝ L = 3)
    (hnu : ¬ IsUnimodular ℝ L) :
    ∀ x ∈ LinearMap.ker (traceAd ℝ L), ∀ y ∈ LinearMap.ker (traceAd ℝ L), ⁅x, y⁆ = 0 := by
  let u := LinearMap.ker (traceAd ℝ L)
  have hu_dim : Module.finrank ℝ u = 2 := finrank_ker_traceAd_eq_two hdim hnu
  let bu : Module.Basis (Fin 2) ℝ u := (Module.finBasis ℝ u).reindex (finCongr hu_dim)
  let v : L := (bu 0 : L)
  let w : L := (bu 1 : L)
  have hv_mem : v ∈ u := (bu 0).2
  have hw_mem : w ∈ u := (bu 1).2
  have hz_ex : ∃ z : L, traceAd ℝ L z ≠ 0 := by
    by_contra hall; push Not at hall; exact hnu ((isUnimodular_iff ℝ L).mpr hall)
  obtain ⟨z, hz⟩ := hz_ex
  let vec : Fin 3 → L := ![v, w, z]
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have htr := congrArg (traceAd ℝ L) hg
    rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_zero] at htr
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, show traceAd ℝ L v = 0 from hv_mem,
      show traceAd ℝ L w = 0 from hw_mem, smul_eq_mul, mul_zero, zero_add] at htr
    have hg2 : g 2 = 0 := (mul_eq_zero.mp htr).resolve_right hz
    rw [Fin.sum_univ_three, hg2, zero_smul, add_zero] at hg
    have hli_u := Fintype.linearIndependent_iff.mp bu.linearIndependent
      (fun i : Fin 2 ↦ g i.castSucc)
      (by simpa only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one] using
        (Subtype.ext hg : g 0 • bu 0 + g 1 • bu 1 = 0))
    intro i; fin_cases i
    · exact hli_u 0
    · exact hli_u 1
    · exact hg2
  let B : Module.Basis (Fin 3) ℝ L := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hB0 : B 0 = v := by simp [B, vec]
  have hB1 : B 1 = w := by simp [B, vec]
  have hB2 : B 2 = z := by simp [B, vec]
  have hrepr2_of_mem {a : L} (ha : a ∈ u) : B.repr a 2 = 0 := by
    have h := congrArg (traceAd ℝ L) (B.sum_repr a)
    rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, hB0, hB1, hB2,
      show traceAd ℝ L v = 0 from hv_mem, show traceAd ℝ L w = 0 from hw_mem,
      show traceAd ℝ L a = 0 from ha] at h
    simp only [smul_eq_mul, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hz
  have hvw_mem : ⁅v, w⁆ ∈ u := traceAd_lie ℝ L v w
  let c : ℝ := bu.repr ⟨⁅v, w⁆, hvw_mem⟩ 0
  let d : ℝ := bu.repr ⟨⁅v, w⁆, hvw_mem⟩ 1
  have hvw_eq : ⁅v, w⁆ = c • v + d • w := by
    have h := congrArg Subtype.val (bu.sum_repr ⟨⁅v, w⁆, hvw_mem⟩)
    rw [Fin.sum_univ_two] at h; exact h.symm
  have hd : d = 0 := by
    have htv : traceAd ℝ L v = 0 := hv_mem
    rw [traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three] at htv
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ad_apply, hB0, hB1, hB2, lie_self,
      map_zero, Finsupp.zero_apply, zero_add] at htv
    have h11 : B.repr ⁅v, w⁆ 1 = d := by
      rw [hvw_eq, ← hB0, ← hB1, map_add, map_smul, map_smul]; simp [B.repr_self]
    have h22 : B.repr ⁅v, z⁆ 2 = 0 := hrepr2_of_mem (traceAd_lie ℝ L v z)
    linarith
  have hc : c = 0 := by
    have htw : traceAd ℝ L w = 0 := hw_mem
    rw [traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_three] at htw
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ad_apply, hB0, hB1, hB2, lie_self,
      map_zero, Finsupp.zero_apply, add_zero] at htw
    have h00 : B.repr ⁅w, v⁆ 0 = -c := by
      rw [← lie_skew, hvw_eq, neg_add, ← neg_smul, ← neg_smul, ← hB0, ← hB1, map_add, map_smul,
        map_smul]; simp [B.repr_self]
    have h22 : B.repr ⁅w, z⁆ 2 = 0 := hrepr2_of_mem (traceAd_lie ℝ L w z)
    linarith
  have hvw0 : ⁅v, w⁆ = 0 := by rw [hvw_eq, hc, hd, zero_smul, zero_smul, add_zero]
  have hwv0 : ⁅w, v⁆ = 0 := by rw [← lie_skew, hvw0, neg_zero]
  intro x hx y hy
  have hx_eq : x = bu.repr ⟨x, hx⟩ 0 • v + bu.repr ⟨x, hx⟩ 1 • w := by
    have h := congrArg Subtype.val (bu.sum_repr ⟨x, hx⟩); rw [Fin.sum_univ_two] at h; exact h.symm
  have hy_eq : y = bu.repr ⟨y, hy⟩ 0 • v + bu.repr ⟨y, hy⟩ 1 • w := by
    have h := congrArg Subtype.val (bu.sum_repr ⟨y, hy⟩); rw [Fin.sum_univ_two] at h; exact h.symm
  rw [hx_eq, hy_eq]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hvw0, hwv0, smul_zero, add_zero]

end UnimodularKernel

section MeeksPerezStructure

private theorem exists_orthonormalBasis_meeksPerez_2d
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (M : E →ₗ[ℝ] E) (htr : LinearMap.trace ℝ E M = 2) :
    ∃ (α β : ℝ) (_ : 0 ≤ α) (_ : 0 ≤ β) (f : OrthonormalBasis (Fin 2) ℝ E),
      M (f 0) = (1 + α) • f 0 + ((1 + α) * β) • f 1 ∧
      M (f 1) = (-(1 - α) * β) • f 0 + (1 - α) • f 1 := by
  let S : E →ₗ[ℝ] E := (LinearMap.adjoint M).comp M
  have hSsymm : S.IsSymmetric := fun x y ↦ by
    change ⟪LinearMap.adjoint M (M x), y⟫ = ⟪x, LinearMap.adjoint M (M y)⟫
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  let g : OrthonormalBasis (Fin 2) ℝ E := hSsymm.eigenvectorBasis hdim
  have horth : ⟪M (g 0), M (g 1)⟫ = 0 := by
    rw [← LinearMap.adjoint_inner_right]
    change ⟪g 0, S (g 1)⟫ = 0
    rw [hSsymm.apply_eigenvectorBasis hdim 1, real_inner_smul_right,
      g.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  let a : ℝ := ⟪g 0, M (g 0)⟫; let b : ℝ := ⟪g 1, M (g 0)⟫
  let c : ℝ := ⟪g 0, M (g 1)⟫; let d : ℝ := ⟪g 1, M (g 1)⟫
  have hM0 : M (g 0) = a • g 0 + b • g 1 := by
    simpa only [Fin.sum_univ_two] using (g.sum_repr' (M (g 0))).symm
  have hM1 : M (g 1) = c • g 0 + d • g 1 := by
    simpa only [Fin.sum_univ_two] using (g.sum_repr' (M (g 1))).symm
  have had : a + d = 2 := by
    rw [LinearMap.trace_eq_sum_inner _ g, Fin.sum_univ_two] at htr; exact htr
  have hacbd : a * c + b * d = 0 := by
    rw [hM0, hM1, inner_add_left, inner_add_right, inner_add_right] at horth
    simp only [real_inner_smul_left, real_inner_smul_right, g.inner_eq_ite] at horth
    norm_num at horth; linarith
  let β₀ : ℝ := if a ≠ 0 then b / a else -c / d
  have hb_eq : b = a * β₀ := by
    by_cases ha : a = 0
    · have hbd : b * d = 0 := by rw [ha, zero_mul, zero_add] at hacbd; exact hacbd
      have hb0 : b = 0 := (mul_eq_zero.mp hbd).resolve_right (by linarith)
      simp [hb0, ha]
    · simp only [β₀, ha, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp
  have hc_eq : c = -(d * β₀) := by
    by_cases ha : a = 0
    · have hd0 : d ≠ 0 := by linarith
      simp only [β₀, ha, ne_eq, not_true_eq_false, ↓reduceIte]; field_simp
    · simp only [β₀, ha, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp; linarith
  have hstep1 : ∃ (a₁ d₁ β₁ : ℝ) (g₁ : OrthonormalBasis (Fin 2) ℝ E),
      d₁ ≤ a₁ ∧ a₁ + d₁ = 2 ∧
      M (g₁ 0) = a₁ • g₁ 0 + (a₁ * β₁) • g₁ 1 ∧
      M (g₁ 1) = (-(d₁ * β₁)) • g₁ 0 + d₁ • g₁ 1 := by
    by_cases hda : d ≤ a
    · exact ⟨a, d, β₀, g, hda, had, by rwa [← hb_eq], by rwa [← hc_eq]⟩
    · let g' := g.reindex (Equiv.swap (0 : Fin 2) 1)
      have hg'0 : g' 0 = g 1 := by simp [g']
      have hg'1 : g' 1 = g 0 := by simp [g']
      refine ⟨d, a, -β₀, g', by linarith, by linarith, ?_, ?_⟩
      · rw [hg'0, hg'1, hM1, hc_eq, add_comm]; congr 1; congr 1; ring
      · rw [hg'0, hg'1, hM0, hb_eq, add_comm]; congr 1; congr 1; ring
  obtain ⟨a₁, d₁, β₁, g₁, hda₁, had₁, hMg₁0, hMg₁1⟩ := hstep1
  have hstep2 : ∃ (β₂ : ℝ) (f : OrthonormalBasis (Fin 2) ℝ E), 0 ≤ β₂ ∧
      M (f 0) = a₁ • f 0 + (a₁ * β₂) • f 1 ∧ M (f 1) = (-(d₁ * β₂)) • f 0 + d₁ • f 1 := by
    by_cases hβ : 0 ≤ β₁
    · exact ⟨β₁, g₁, hβ, hMg₁0, hMg₁1⟩
    · let v : Fin 2 → E := ![g₁ 0, -g₁ 1]
      have hon : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]; intro i j
        fin_cases i <;> fin_cases j <;> simp [v, g₁.inner_eq_ite]
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        rw [Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hon.linearIndependent).trans (by simp [hdim]))]
      let f := OrthonormalBasis.mk hon hsp
      have hf0 : f 0 = g₁ 0 := by simp [f, OrthonormalBasis.coe_mk, v]
      have hf1 : f 1 = -g₁ 1 := by simp [f, OrthonormalBasis.coe_mk, v]
      refine ⟨-β₁, f, by linarith, ?_, ?_⟩
      · rw [hf0, hf1, hMg₁0, smul_neg, mul_neg, ← neg_smul, neg_neg]
      · rw [hf0, hf1, map_neg, hMg₁1, neg_add, ← neg_smul, smul_neg, neg_neg, ← neg_smul]
        congr 2; ring
  obtain ⟨β₂, f, hβ₂, hMf0, hMf1⟩ := hstep2
  refine ⟨(a₁ - d₁) / 2, β₂, by linarith, hβ₂, f, ?_, ?_⟩
  · rw [show 1 + (a₁ - d₁) / 2 = a₁ by linarith]; exact hMf0
  · rw [show 1 - (a₁ - d₁) / 2 = d₁ by linarith, show -d₁ * β₂ = -(d₁ * β₂) by ring]; exact hMf1

private theorem exists_extendOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (u : Submodule ℝ E) (b : OrthonormalBasis (Fin 2) ℝ u) {e₂ : E}
    (he₂_mem : e₂ ∈ uᗮ) (he₂_norm : ‖e₂‖ = 1) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ E, e 0 = (b 0 : E) ∧ e 1 = (b 1 : E) ∧ e 2 = e₂ := by
  let v : Fin 3 → E := ![(b 0 : E), (b 1 : E), e₂]
  have hon : Orthonormal ℝ v := by
    have h02 : ⟪(b 0 : E), e₂⟫ = 0 := Submodule.inner_right_of_mem_orthogonal (b 0).2 he₂_mem
    have h12 : ⟪(b 1 : E), e₂⟫ = 0 := Submodule.inner_right_of_mem_orthogonal (b 1).2 he₂_mem
    have h01 : ⟪(b 0 : E), (b 1 : E)⟫ = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
    have hn0 : ‖(b 0 : E)‖ = 1 := b.orthonormal.1 0
    have hn1 : ‖(b 1 : E)‖ = 1 := b.orthonormal.1 1
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [v, hn0, hn1, he₂_norm]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simpa [v] using h01
        | simpa [v, real_inner_comm] using h01
        | simpa [v] using h02
        | simpa [v, real_inner_comm] using h02
        | simpa [v] using h12
        | simpa [v, real_inner_comm] using h12
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hon.linearIndependent).trans (by simp [hdim]))]
  exact ⟨OrthonormalBasis.mk hon hsp,
    by simp [OrthonormalBasis.coe_mk, v],
    by simp [OrthonormalBasis.coe_mk, v],
    by simp [OrthonormalBasis.coe_mk, v]⟩

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Meeks--Pérez structure theorem for 3D non-unimodular metric Lie algebras.** Every
three-dimensional non-unimodular real metric Lie algebra admits a positive scale factor $s > 0$,
parameters $\alpha \ge 0$ and $\beta \ge 0$, and an orthonormal basis $(e_0, e_1, e_2)$ with
$[e_0, e_1] = 0$, $[e_1, e_2] = s\bigl((1 - \alpha)\beta e_0 + (\alpha - 1) e_1\bigr)$, and
$[e_2, e_0] = s\bigl((1 + \alpha) e_0 + (1 + \alpha)\beta e_1\bigr)$. -/
theorem exists_isMeeksPerezBasis_of_not_isUnimodular (hdim : Module.finrank ℝ L = 3)
    (hnu : ¬ IsUnimodular ℝ L) :
    ∃ (s : ℝ) (_ : 0 < s) (α β : ℝ) (_ : 0 ≤ α) (_ : 0 ≤ β)
      (e : OrthonormalBasis (Fin 3) ℝ L),
      ⁅e 0, e 1⁆ = 0 ∧
      ⁅e 1, e 2⁆ = s • (((1 - α) * β) • e 0 + (α - 1) • e 1) ∧
      ⁅e 2, e 0⁆ = s • ((1 + α) • e 0 + ((1 + α) * β) • e 1) := by
  let u : Submodule ℝ L := LinearMap.ker (traceAd ℝ L)
  have hu_dim : Module.finrank ℝ u = 2 := finrank_ker_traceAd_eq_two hdim hnu
  have hu_ab := isLieAbelian_ker_traceAd hdim hnu
  have horth_dim : Module.finrank ℝ uᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal u
    rw [hu_dim, hdim] at hsum; omega
  have hne_bot : uᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at horth_dim; exact one_ne_zero horth_dim.symm
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let e₂₀ : L := ‖w₀‖⁻¹ • w₀
  have he₂₀_mem : e₂₀ ∈ uᗮ := Submodule.smul_mem _ _ hw₀_mem
  have he₂₀_norm : ‖e₂₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have he₂₀_tr_ne : traceAd ℝ L e₂₀ ≠ 0 := by
    intro htr0
    have h0 : ⟪e₂₀, e₂₀⟫ = 0 := Submodule.inner_right_of_mem_orthogonal htr0 he₂₀_mem
    rw [real_inner_self_eq_norm_sq, he₂₀_norm] at h0; norm_num at h0
  let e₂ : L := if 0 < traceAd ℝ L e₂₀ then e₂₀ else -e₂₀
  have he₂_mem : e₂ ∈ uᗮ := by
    by_cases h : 0 < traceAd ℝ L e₂₀
    · simpa only [e₂, h, ↓reduceIte] using he₂₀_mem
    · simpa only [e₂, h, ↓reduceIte] using Submodule.neg_mem _ he₂₀_mem
  have he₂_norm : ‖e₂‖ = 1 := by
    by_cases h : 0 < traceAd ℝ L e₂₀
    · simpa only [e₂, h, ↓reduceIte] using he₂₀_norm
    · simpa only [e₂, h, ↓reduceIte, norm_neg] using he₂₀_norm
  have he₂_tr_pos : 0 < traceAd ℝ L e₂ := by
    by_cases h : 0 < traceAd ℝ L e₂₀
    · simp only [e₂, h, ↓reduceIte]
    · simp only [e₂, h, ↓reduceIte, map_neg]
      linarith [lt_of_le_of_ne (not_lt.mp h) he₂₀_tr_ne]
  let s : ℝ := traceAd ℝ L e₂ / 2
  have hs_pos : 0 < s := by positivity
  let M : u →ₗ[ℝ] u :=
    { toFun := fun x ↦ ⟨s⁻¹ • ⁅e₂, (x : L)⁆, Submodule.smul_mem u _ (traceAd_lie ℝ L e₂ x)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [Submodule.coe_add, lie_add, smul_add])
      map_smul' := fun c x ↦ Subtype.ext (by
        change s⁻¹ • ⁅e₂, c • (x : L)⁆ = c • (s⁻¹ • ⁅e₂, (x : L)⁆)
        rw [lie_smul, smul_comm]) }
  have hM_tr : LinearMap.trace ℝ u M = 2 := by
    let b₀ : OrthonormalBasis (Fin 2) ℝ u := (stdOrthonormalBasis ℝ u).reindex (finCongr hu_dim)
    obtain ⟨B₀, hB0, hB1, hB2⟩ := exists_extendOrthonormalBasis hdim u b₀ he₂_mem he₂_norm
    have htr_e2 : traceAd ℝ L e₂ = ⟪(b₀ 0 : L), ⁅e₂, (b₀ 0 : L)⁆⟫ +
        ⟪(b₀ 1 : L), ⁅e₂, (b₀ 1 : L)⁆⟫ := by
      rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ B₀, Fin.sum_univ_three,
        ad_apply, ad_apply, ad_apply, hB0, hB1, hB2, lie_self, inner_zero_right, add_zero]
    rw [LinearMap.trace_eq_sum_inner _ b₀, Fin.sum_univ_two]
    change ⟪(b₀ 0 : L), s⁻¹ • ⁅e₂, (b₀ 0 : L)⁆⟫ + ⟪(b₀ 1 : L), s⁻¹ • ⁅e₂, (b₀ 1 : L)⁆⟫ = 2
    rw [real_inner_smul_right, real_inner_smul_right, ← mul_add, ← htr_e2]
    dsimp only [s]; field_simp
  obtain ⟨α, β, hα, hβ, f, hMf0, hMf1⟩ := exists_orthonormalBasis_meeksPerez_2d hu_dim M hM_tr
  obtain ⟨e, he0, he1, he2⟩ := exists_extendOrthonormalBasis hdim u f he₂_mem he₂_norm
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h20 : ⁅e 2, e 0⁆ = s • ((1 + α) • e 0 + ((1 + α) * β) • e 1) := by
    have h := congrArg (fun x : u ↦ s • (x : L)) hMf0
    dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at h
    simpa only [he0, he1, he2, Submodule.coe_add, Submodule.coe_smul_of_tower] using h
  have h21 : ⁅e 2, e 1⁆ = s • ((-(1 - α) * β) • e 0 + (1 - α) • e 1) := by
    have h := congrArg (fun x : u ↦ s • (x : L)) hMf1
    dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at h
    simpa only [he0, he1, he2, Submodule.coe_add, Submodule.coe_smul_of_tower] using h
  refine ⟨s, hs_pos, α, β, hα, hβ, e, ?_, ?_, h20⟩
  · rw [he0, he1]; exact hu_ab _ (f 0).2 _ (f 1).2
  · rw [← lie_skew, h21, ← smul_neg, neg_add, ← neg_smul, ← neg_smul]
    congr 2 <;> congr 1 <;> ring

/-- Normalized Meeks--Pérez structure theorem: if the adjoint trace functional of a
three-dimensional real metric Lie algebra has operator norm $2$, then the algebra admits an exact
orthonormal Meeks--Pérez basis with $\alpha \ge 0$ and $\beta \ge 0$. -/
theorem exists_isMeeksPerezBasis_of_norm_traceAd_eq_two (hdim : Module.finrank ℝ L = 3)
    (hnorm : ‖(traceAd ℝ L).toContinuousLinearMap‖ = 2) :
    ∃ (α β : ℝ) (_ : 0 ≤ α) (_ : 0 ≤ β) (e : OrthonormalBasis (Fin 3) ℝ L),
      IsMeeksPerezBasis e α β := by
  have hnu : ¬ IsUnimodular ℝ L := fun hu ↦ by
    rw [traceAd_eq_zero_of_isUnimodular ℝ L] at hnorm; simp at hnorm
  obtain ⟨s, hs_pos, α, β, hα, hβ, e, h01, h12, h20⟩ :=
    exists_isMeeksPerezBasis_of_not_isUnimodular hdim hnu
  have h10 : ⁅e 1, e 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
  have h02 : ⁅e 0, e 2⁆ = s • ((-(1 + α)) • e 0 + (-((1 + α) * β)) • e 1) := by
    rw [← lie_skew, h20, ← smul_neg, neg_add, ← neg_smul, ← neg_smul]
  have h21 : ⁅e 2, e 1⁆ = s • ((-(1 - α) * β) • e 0 + (1 - α) • e 1) := by
    rw [← lie_skew, h12, ← smul_neg, neg_add, ← neg_smul, ← neg_smul]
    congr 2 <;> congr 1 <;> ring
  have htr0 : traceAd ℝ L (e 0) = 0 := by
    rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
    simp only [ad_apply, lie_self, h01, h02, inner_zero_right, inner_add_right,
      real_inner_smul_right, e.inner_eq_ite]; norm_num
  have htr1 : traceAd ℝ L (e 1) = 0 := by
    rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
    simp only [ad_apply, lie_self, h10, h12, inner_zero_right, inner_add_right,
      real_inner_smul_right, e.inner_eq_ite]; norm_num
  have htr2 : traceAd ℝ L (e 2) = 2 * s := by
    rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
    simp only [ad_apply, lie_self, h20, h21, inner_zero_right, inner_add_right,
      real_inner_smul_right, e.inner_eq_ite]; norm_num; ring
  have hdual : (traceAd ℝ L).toContinuousLinearMap =
      InnerProductSpace.toDual ℝ L ((2 * s) • e 2) := by
    ext x
    rw [LinearMap.coe_toContinuousLinearMap', InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left]
    conv_lhs => rw [← e.sum_repr' x]
    rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, htr0, htr1, htr2]
    simp [mul_comm]
  rw [hdual, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by linarith),
    e.orthonormal.1 2, mul_one] at hnorm
  have hs1 : s = 1 := by linarith
  subst hs1
  exact ⟨α, β, hα, hβ, e, h01, by simpa only [one_smul] using h12,
    by simpa only [one_smul] using h20⟩

end MeeksPerezStructure

/-! ### Exact Koszul Connection, Curvature, Ricci, and Euler--Arnold Equations -/

namespace IsMeeksPerezBasis

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {e : OrthonormalBasis (Fin 3) ℝ L} {α β : ℝ}

omit [FiniteDimensional ℝ L] in
private theorem eq_of_inner_basis (w₁ w₂ : L) (hw : ∀ k : Fin 3, ⟪w₁, e k⟫ = ⟪w₂, e k⟫) :
    w₁ = w₂ := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [← e.sum_repr' z, Fin.sum_univ_three]
  simp only [inner_add_right, real_inner_smul_right, hw]

/-- Koszul formula $\nabla_{e_0} e_0 = (1 + \alpha) e_2$. -/
theorem metricLeviCivita_zero_zero (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 0) (e 0) = (1 + α) • e 2 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, lie_self, inner_zero_left]
  fin_cases k <;>
    simp [h.lie_zero_one, h.lie_one_zero, h.lie_zero_two, h.lie_two_zero,
      inner_add_left, real_inner_smul_left, e.inner_eq_ite]

/-- Koszul formula $\nabla_{e_0} e_1 = (\alpha \beta) e_2$. -/
theorem metricLeviCivita_zero_one (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 0) (e 1) = (α * β) • e 2 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, h.lie_zero_one, inner_zero_left]
  fin_cases k <;>
    simp [h.lie_one_zero, h.lie_one_two, h.lie_two_zero,
      inner_add_left, real_inner_smul_left, e.inner_eq_ite]; ring

/-- Koszul formula $\nabla_{e_0} e_2 = -(1 + \alpha) e_0 - (\alpha \beta) e_1$. -/
theorem metricLeviCivita_zero_two (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 0) (e 2) = -(1 + α) • e 0 - (α * β) • e 1 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, h.lie_zero_two]
  fin_cases k <;>
    simp [h.lie_two_zero, h.lie_two_one, h.lie_one_zero,
      inner_add_left, inner_sub_left, real_inner_smul_left, e.inner_eq_ite] <;> ring

/-- Koszul formula $\nabla_{e_1} e_0 = (\alpha \beta) e_2$. -/
theorem metricLeviCivita_one_zero (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 1) (e 0) = (α * β) • e 2 := by
  have htor := metricLeviCivita_sub_swap (e 0) (e 1)
  rw [h.lie_zero_one, h.metricLeviCivita_zero_one, sub_eq_zero] at htor
  exact htor.symm

/-- Koszul formula $\nabla_{e_1} e_1 = (1 - \alpha) e_2$. -/
theorem metricLeviCivita_one_one (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 1) (e 1) = (1 - α) • e 2 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, lie_self, inner_zero_left]
  fin_cases k <;>
    simp [h.lie_zero_one, h.lie_one_zero, h.lie_one_two, h.lie_two_one,
      inner_add_left, real_inner_smul_left, e.inner_eq_ite]

/-- Koszul formula $\nabla_{e_1} e_2 = -(\alpha \beta) e_0 - (1 - \alpha) e_1$. -/
theorem metricLeviCivita_one_two (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 1) (e 2) = -(α * β) • e 0 - (1 - α) • e 1 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, h.lie_one_two]
  fin_cases k <;>
    simp [h.lie_two_zero, h.lie_two_one, h.lie_zero_one,
      inner_add_left, inner_sub_left, real_inner_smul_left, e.inner_eq_ite] <;> ring

/-- Koszul formula $\nabla_{e_2} e_0 = \beta e_1$. -/
theorem metricLeviCivita_two_zero (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 2) (e 0) = β • e 1 := by
  have hsum : metricLeviCivita (e 2) (e 0) = metricLeviCivita (e 0) (e 2) + ⁅e 2, e 0⁆ := by
    rw [← metricLeviCivita_sub_swap (e 2) (e 0)]; abel
  rw [hsum, h.metricLeviCivita_zero_two, h.lie_two_zero]; module

/-- Koszul formula $\nabla_{e_2} e_1 = -\beta e_0$. -/
theorem metricLeviCivita_two_one (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 2) (e 1) = -β • e 0 := by
  have hsum : metricLeviCivita (e 2) (e 1) = metricLeviCivita (e 1) (e 2) + ⁅e 2, e 1⁆ := by
    rw [← metricLeviCivita_sub_swap (e 2) (e 1)]; abel
  rw [hsum, h.metricLeviCivita_one_two, h.lie_two_one]; module

/-- Koszul formula $\nabla_{e_2} e_2 = 0$. -/
theorem metricLeviCivita_two_two (h : IsMeeksPerezBasis e α β) :
    metricLeviCivita (e 2) (e 2) = 0 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, lie_self, inner_zero_left]
  fin_cases k <;>
    simp [h.lie_zero_two, h.lie_two_zero, h.lie_one_two, h.lie_two_one,
      inner_add_left, real_inner_smul_left, e.inner_eq_ite]

/-- In a Meeks--Pérez basis, $R(e_i, e_j) e_k = 0$ whenever $i, j, k$ are pairwise distinct. -/
theorem metricCurvature_eq_zero_of_distinct (h : IsMeeksPerezBasis e α β) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    metricCurvature (e i) (e j) (e k) = 0 := by
  rw [metricCurvature_def]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals dsimp at hij hjk hki ⊢
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hki
    | (simp only [h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two,
        h.lie_two_zero, h.lie_two_one,
        h.metricLeviCivita_zero_zero, h.metricLeviCivita_zero_one, h.metricLeviCivita_zero_two,
        h.metricLeviCivita_one_zero, h.metricLeviCivita_one_one, h.metricLeviCivita_one_two,
        h.metricLeviCivita_two_zero, h.metricLeviCivita_two_one, h.metricLeviCivita_two_two,
        metricLeviCivita_add_left, metricLeviCivita_sub_right,
        metricLeviCivita_smul_left, metricLeviCivita_smul_right, metricLeviCivita_zero_left];
       module)

/-- Exact curvature tensor $R(e_0, e_1) e_1 = (-1 + \alpha^2(1 + \beta^2)) e_0$. -/
theorem metricCurvature_zero_one_one (h : IsMeeksPerezBasis e α β) :
    metricCurvature (e 0) (e 1) (e 1) = (-1 + α ^ 2 * (1 + β ^ 2)) • e 0 := by
  rw [metricCurvature_def, h.metricLeviCivita_one_one, h.metricLeviCivita_zero_one,
    h.lie_zero_one, metricLeviCivita_zero_left, sub_zero, metricLeviCivita_smul_right,
    metricLeviCivita_smul_right, h.metricLeviCivita_zero_two, h.metricLeviCivita_one_two]
  module

/-- Exact curvature tensor
$R(e_1, e_2) e_2 = (-1 + 2\alpha(1 + \beta^2) - \alpha^2(1 + \beta^2)) e_1$. -/
theorem metricCurvature_one_two_two (h : IsMeeksPerezBasis e α β) :
    metricCurvature (e 1) (e 2) (e 2) =
      (-1 + 2 * α * (1 + β ^ 2) - α ^ 2 * (1 + β ^ 2)) • e 1 := by
  rw [metricCurvature_def, h.metricLeviCivita_two_two, metricLeviCivita_zero_right,
    h.metricLeviCivita_one_two, h.lie_one_two, metricLeviCivita_sub_right,
    metricLeviCivita_smul_right, metricLeviCivita_smul_right, metricLeviCivita_add_left,
    metricLeviCivita_smul_left, metricLeviCivita_smul_left, h.metricLeviCivita_two_zero,
    h.metricLeviCivita_two_one, h.metricLeviCivita_zero_two, h.metricLeviCivita_one_two]
  module

/-- Exact curvature tensor
$R(e_0, e_2) e_2 = (-1 - 2\alpha(1 + \beta^2) - \alpha^2(1 + \beta^2)) e_0$. -/
theorem metricCurvature_zero_two_two (h : IsMeeksPerezBasis e α β) :
    metricCurvature (e 0) (e 2) (e 2) =
      (-1 - 2 * α * (1 + β ^ 2) - α ^ 2 * (1 + β ^ 2)) • e 0 := by
  rw [metricCurvature_def, h.metricLeviCivita_two_two, metricLeviCivita_zero_right,
    h.metricLeviCivita_zero_two, h.lie_zero_two, metricLeviCivita_sub_right,
    metricLeviCivita_smul_right, metricLeviCivita_smul_right, metricLeviCivita_add_left,
    metricLeviCivita_smul_left, metricLeviCivita_smul_left, h.metricLeviCivita_two_zero,
    h.metricLeviCivita_two_one, h.metricLeviCivita_zero_two, h.metricLeviCivita_one_two]
  module

/-- Sectional curvature $K(e_0, e_1) = -1 + \alpha^2(1 + \beta^2)$. -/
theorem metricSectionalNum_zero_one (h : IsMeeksPerezBasis e α β) :
    metricSectionalNum (e 0) (e 1) = -1 + α ^ 2 * (1 + β ^ 2) := by
  rw [metricSectionalNum_def, h.metricCurvature_zero_one_one, real_inner_smul_left,
    e.inner_eq_one 0, mul_one]

/-- Sectional curvature $K(e_1, e_2) = -1 + 2\alpha(1 + \beta^2) - \alpha^2(1 + \beta^2)$. -/
theorem metricSectionalNum_one_two (h : IsMeeksPerezBasis e α β) :
    metricSectionalNum (e 1) (e 2) = -1 + 2 * α * (1 + β ^ 2) - α ^ 2 * (1 + β ^ 2) := by
  rw [metricSectionalNum_def, h.metricCurvature_one_two_two, real_inner_smul_left,
    e.inner_eq_one 1, mul_one]

/-- Sectional curvature $K(e_2, e_0) = -1 - 2\alpha(1 + \beta^2) - \alpha^2(1 + \beta^2)$. -/
theorem metricSectionalNum_two_zero (h : IsMeeksPerezBasis e α β) :
    metricSectionalNum (e 2) (e 0) = -1 - 2 * α * (1 + β ^ 2) - α ^ 2 * (1 + β ^ 2) := by
  rw [metricSectionalNum_comm, metricSectionalNum_def, h.metricCurvature_zero_two_two,
    real_inner_smul_left, e.inner_eq_one 0, mul_one]

/-- A Meeks--Pérez basis diagonalizes the Ricci tensor: $\mathrm{Ric}(e_i, e_j) = 0$ for $i \ne j$.
-/
theorem metricRicci_eq_zero_of_ne (h : IsMeeksPerezBasis e α β) {i j : Fin 3} (hij : i ≠ j) :
    metricRicci (e i) (e j) = 0 := by
  rw [metricRicci_eq_sum_inner e]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; rw [metricCurvature_self, inner_zero_right]
  · by_cases hkj : k = j
    · subst hkj
      have hz : ⟪metricCurvature (e k) (e i) (e k), e k⟫ = 0 := by
        have had := inner_metricCurvature_add (e k) (e i) (e k) (e k)
        rw [real_inner_comm (metricCurvature (e k) (e i) (e k)) (e k)] at had; linarith
      rw [real_inner_comm, hz]
    · rw [h.metricCurvature_eq_zero_of_distinct hki hij (Ne.symm hkj), inner_zero_right]

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_0, e_0) = -2(1 + \alpha(1 + \beta^2))$. -/
theorem metricRicci_zero_zero (h : IsMeeksPerezBasis e α β) :
    metricRicci (e 0) (e 0) = -2 * (1 + α * (1 + β ^ 2)) := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    zero_add, metricSectionalNum_comm (e 1) (e 0), h.metricSectionalNum_zero_one,
    h.metricSectionalNum_two_zero]; ring

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_1, e_1) = -2(1 - \alpha(1 + \beta^2))$. -/
theorem metricRicci_one_one (h : IsMeeksPerezBasis e α β) :
    metricRicci (e 1) (e 1) = -2 * (1 - α * (1 + β ^ 2)) := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    add_zero, h.metricSectionalNum_zero_one, metricSectionalNum_comm (e 2) (e 1),
    h.metricSectionalNum_one_two]; ring

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_2, e_2) = -2(1 + \alpha^2(1 + \beta^2))$. -/
theorem metricRicci_two_two (h : IsMeeksPerezBasis e α β) :
    metricRicci (e 2) (e 2) = -2 * (1 + α ^ 2 * (1 + β ^ 2)) := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    add_zero, metricSectionalNum_comm (e 0) (e 2), h.metricSectionalNum_two_zero,
    h.metricSectionalNum_one_two]; ring

/-- Hyperbolic space specialization: when $\alpha = 0$, every coordinate plane has sectional
curvature $-1$. -/
theorem metricSectionalNum_of_alpha_zero (h : IsMeeksPerezBasis e 0 β) {i j : Fin 3}
    (hij : i ≠ j) :
    metricSectionalNum (e i) (e j) = -1 := by
  fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
  · exact absurd rfl hij
  · rw [h.metricSectionalNum_zero_one]; ring
  · rw [metricSectionalNum_comm, h.metricSectionalNum_two_zero]; ring
  · rw [metricSectionalNum_comm, h.metricSectionalNum_zero_one]; ring
  · exact absurd rfl hij
  · rw [h.metricSectionalNum_one_two]; ring
  · rw [h.metricSectionalNum_two_zero]; ring
  · rw [metricSectionalNum_comm, h.metricSectionalNum_one_two]; ring
  · exact absurd rfl hij

/-- Hyperbolic space specialization: when $\alpha = 0$, the Ricci tensor satisfies
$\mathrm{Ric}(e_i, e_i) = -2$ for all $i$. -/
theorem metricRicci_of_alpha_zero (h : IsMeeksPerezBasis e 0 β) (i : Fin 3) :
    metricRicci (e i) (e i) = -2 := by
  fin_cases i <;> dsimp
  · rw [h.metricRicci_zero_zero]; ring
  · rw [h.metricRicci_one_one]; ring
  · rw [h.metricRicci_two_two]; ring

/-- When $\alpha = 1$, two Ricci eigenvalues coincide:
$\mathrm{Ric}(e_0, e_0) = \mathrm{Ric}(e_2, e_2) = -2(2 + \beta^2)$ and
$\mathrm{Ric}(e_1, e_1) = 2\beta^2$. -/
theorem metricRicci_of_alpha_one (h : IsMeeksPerezBasis e 1 β) :
    metricRicci (e 0) (e 0) = metricRicci (e 2) (e 2) ∧
    metricRicci (e 0) (e 0) = -2 * (2 + β ^ 2) ∧
    metricRicci (e 1) (e 1) = 2 * β ^ 2 := by
  rw [h.metricRicci_zero_zero, h.metricRicci_one_one, h.metricRicci_two_two]
  exact ⟨by ring, by ring, by ring⟩

/-- At $(\alpha, \beta) = (-1, 0)$ (product $\mathbb{H}^2(-4) \times \mathbb{R}$),
$K(e_1, e_2) = -4$ while $K(e_0, e_1) = K(e_2, e_0) = 0$. -/
theorem metricSectionalNum_of_alpha_neg_one_beta_zero (h : IsMeeksPerezBasis e (-1) 0) :
    metricSectionalNum (e 1) (e 2) = -4 ∧
    metricSectionalNum (e 0) (e 1) = 0 ∧
    metricSectionalNum (e 2) (e 0) = 0 := by
  rw [h.metricSectionalNum_one_two, h.metricSectionalNum_zero_one, h.metricSectionalNum_two_zero]
  norm_num

/-! ### Non-Unimodular Euler--Arnold Geodesic ODEs -/

/-- First coordinate of the Euler--Arnold drift in a Meeks--Pérez basis:
$\langle B(u), e_0 \rangle = -(1 + \alpha)(x + \beta y) z$. -/
theorem inner_eulerArnoldDrift_zero (h : IsMeeksPerezBasis e α β) (u : L) :
    ⟪eulerArnoldDrift u, e 0⟫ = -(1 + α) * (⟪u, e 0⟫ + β * ⟪u, e 1⟫) * ⟪u, e 2⟫ := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, h.lie_zero_one, h.lie_zero_two,
    inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Second coordinate of the Euler--Arnold drift in a Meeks--Pérez basis:
$\langle B(u), e_1 \rangle = -(1 - \alpha)(y - \beta x) z$. -/
theorem inner_eulerArnoldDrift_one (h : IsMeeksPerezBasis e α β) (u : L) :
    ⟪eulerArnoldDrift u, e 1⟫ = -(1 - α) * (⟪u, e 1⟫ - β * ⟪u, e 0⟫) * ⟪u, e 2⟫ := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, add_zero, h.lie_one_zero,
    h.lie_one_two, inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Third coordinate of the Euler--Arnold drift in a Meeks--Pérez basis:
$\langle B(u), e_2 \rangle = (1 + \alpha) x^2 + 2\alpha\beta x y + (1 - \alpha) y^2$. -/
theorem inner_eulerArnoldDrift_two (h : IsMeeksPerezBasis e α β) (u : L) :
    ⟪eulerArnoldDrift u, e 2⟫ =
      (1 + α) * ⟪u, e 0⟫ ^ 2 + 2 * α * β * ⟪u, e 0⟫ * ⟪u, e 1⟫ + (1 - α) * ⟪u, e 1⟫ ^ 2 := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, h.lie_two_zero, h.lie_two_one,
    inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Explicit expansion of the Euler--Arnold drift in a Meeks--Pérez basis. -/
theorem eulerArnoldDrift_eq (h : IsMeeksPerezBasis e α β) (u : L) :
    eulerArnoldDrift u =
      (-(1 + α) * (⟪u, e 0⟫ + β * ⟪u, e 1⟫) * ⟪u, e 2⟫) • e 0 +
      (-(1 - α) * (⟪u, e 1⟫ - β * ⟪u, e 0⟫) * ⟪u, e 2⟫) • e 1 +
      ((1 + α) * ⟪u, e 0⟫ ^ 2 + 2 * α * β * ⟪u, e 0⟫ * ⟪u, e 1⟫ +
        (1 - α) * ⟪u, e 1⟫ ^ 2) • e 2 := by
  rw [← e.sum_repr' (eulerArnoldDrift u), Fin.sum_univ_three,
    real_inner_comm (eulerArnoldDrift u) (e 0), h.inner_eulerArnoldDrift_zero,
    real_inner_comm (eulerArnoldDrift u) (e 1), h.inner_eulerArnoldDrift_one,
    real_inner_comm (eulerArnoldDrift u) (e 2), h.inner_eulerArnoldDrift_two]

/-- Equivalence between the vector Euler--Arnold equation $\dot{u} = -B(u)$ and the three scalar
non-unimodular Euler--Arnold ODEs in a Meeks--Pérez basis. -/
theorem hasDerivAt_neg_eulerArnoldDrift_iff (h : IsMeeksPerezBasis e α β) (u : ℝ → L) (t : ℝ) :
    HasDerivAt u (-(eulerArnoldDrift (u t))) t ↔
      HasDerivAt (fun s ↦ ⟪u s, e 0⟫)
          ((1 + α) * (⟪u t, e 0⟫ + β * ⟪u t, e 1⟫) * ⟪u t, e 2⟫) t ∧
      HasDerivAt (fun s ↦ ⟪u s, e 1⟫)
          ((1 - α) * (⟪u t, e 1⟫ - β * ⟪u t, e 0⟫) * ⟪u t, e 2⟫) t ∧
      HasDerivAt (fun s ↦ ⟪u s, e 2⟫)
          (-((1 + α) * ⟪u t, e 0⟫ ^ 2 + 2 * α * β * ⟪u t, e 0⟫ * ⟪u t, e 1⟫ +
            (1 - α) * ⟪u t, e 1⟫ ^ 2)) t := by
  refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have hd := hu.inner ℝ (hasDerivAt_const t (e 0))
    rw [inner_neg_left, h.inner_eulerArnoldDrift_zero, inner_zero_right, zero_add] at hd
    convert hd using 1; ring
  · have hd := hu.inner ℝ (hasDerivAt_const t (e 1))
    rw [inner_neg_left, h.inner_eulerArnoldDrift_one, inner_zero_right, zero_add] at hd
    convert hd using 1; ring
  · simpa only [inner_neg_left, h.inner_eulerArnoldDrift_two, inner_zero_right, zero_add] using
      hu.inner ℝ (hasDerivAt_const t (e 2))
  · have hsum := ((h0.smul_const (e 0)).add (h1.smul_const (e 1))).add (h2.smul_const (e 2))
    have hfun : (((fun y ↦ ⟪u y, e 0⟫ • e 0) + fun y ↦ ⟪u y, e 1⟫ • e 1) +
        fun y ↦ ⟪u y, e 2⟫ • e 2) = u := by
      ext s; have hs := e.sum_repr' (u s); rw [Fin.sum_univ_three] at hs
      simpa only [Pi.add_apply, real_inner_comm (e _)] using hs
    have hval :
        ((1 + α) * (⟪u t, e 0⟫ + β * ⟪u t, e 1⟫) * ⟪u t, e 2⟫) • e 0 +
        ((1 - α) * (⟪u t, e 1⟫ - β * ⟪u t, e 0⟫) * ⟪u t, e 2⟫) • e 1 +
        (-((1 + α) * ⟪u t, e 0⟫ ^ 2 + 2 * α * β * ⟪u t, e 0⟫ * ⟪u t, e 1⟫ +
          (1 - α) * ⟪u t, e 1⟫ ^ 2)) • e 2 = -(eulerArnoldDrift (u t)) := by
      rw [h.eulerArnoldDrift_eq]; module
    rwa [hfun, hval] at hsum

/-- Zero-RHS differential identities for any solution of the non-unimodular Euler--Arnold equation
$\dot{u} = -B(u)$ in a Meeks--Pérez basis. -/
theorem deriv_eq_of_hasDerivAt_neg_eulerArnoldDrift (h : IsMeeksPerezBasis e α β) {u : ℝ → L}
    {t : ℝ} (hu : HasDerivAt u (-(eulerArnoldDrift (u t))) t) :
    deriv (fun s ↦ ⟪u s, e 0⟫) t -
        (1 + α) * (⟪u t, e 0⟫ + β * ⟪u t, e 1⟫) * ⟪u t, e 2⟫ = 0 ∧
    deriv (fun s ↦ ⟪u s, e 1⟫) t -
        (1 - α) * (⟪u t, e 1⟫ - β * ⟪u t, e 0⟫) * ⟪u t, e 2⟫ = 0 ∧
    deriv (fun s ↦ ⟪u s, e 2⟫) t +
        (1 + α) * ⟪u t, e 0⟫ ^ 2 + 2 * α * β * ⟪u t, e 0⟫ * ⟪u t, e 1⟫ +
        (1 - α) * ⟪u t, e 1⟫ ^ 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := (h.hasDerivAt_neg_eulerArnoldDrift_iff u t).mp hu
  rw [h0.deriv, h1.deriv, h2.deriv]
  exact ⟨by ring, by ring, by ring⟩

end IsMeeksPerezBasis

/-! ### Explicit 3D Non-Unimodular Carrier `MeeksPerez3` and Complete Invariant -/

/-- The canonical three-dimensional non-unimodular metric Lie algebra on
`EuclideanSpace ℝ (Fin 3)` with Meeks--Pérez normal form parameters $(\alpha, \beta)$. -/
def MeeksPerez3 (_α _β : ℝ) : Type :=
  EuclideanSpace ℝ (Fin 3)

namespace MeeksPerez3

variable {α β : ℝ}

/-- Underlying Euclidean coordinate vector of an element of `MeeksPerez3 α β`. -/
def toEuclidean (u : MeeksPerez3 α β) : EuclideanSpace ℝ (Fin 3) := u

/-- Construct an element of `MeeksPerez3 α β` from `EuclideanSpace ℝ (Fin 3)`. -/
def ofEuclidean (u : EuclideanSpace ℝ (Fin 3)) : MeeksPerez3 α β := u

@[ext]
theorem ext {u v : MeeksPerez3 α β} (h : ∀ i : Fin 3, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

/-- Normed Lie ring structure on `MeeksPerez3 α β`. -/
instance instNormedLieRing : PaperLib.NormedLieRing (MeeksPerez3 α β) :=
  let instN : NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let br (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![
      (1 + α) * (u 2 * v 0 - u 0 * v 2) + (1 - α) * β * (u 1 * v 2 - u 2 * v 1),
      (1 + α) * β * (u 2 * v 0 - u 0 * v 2) + (α - 1) * (u 1 * v 2 - u 2 * v 1),
      0]
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ br u v
          map_add' := fun v w ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
          map_smul' := fun c v ↦ PiLp.ext fun i ↦ by
            fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                              dsimp; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
        fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
        fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                          dsimp; ring }
  { toNormedAddCommGroup := instN
    bracket := fun u v ↦ ofEuclidean (br u.toEuclidean v.toEuclidean)
    add_lie := fun u v w ↦ ext fun i ↦ by
      change br (u.toEuclidean + v.toEuclidean) w.toEuclidean i =
        br u.toEuclidean w.toEuclidean i + br v.toEuclidean w.toEuclidean i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_add := fun u v w ↦ ext fun i ↦ by
      change br u.toEuclidean (v.toEuclidean + w.toEuclidean) i =
        br u.toEuclidean v.toEuclidean i + br u.toEuclidean w.toEuclidean i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_self := fun u ↦ ext fun i ↦ by
      change br u.toEuclidean u.toEuclidean i = 0
      fin_cases i
      · dsimp [br]; ring
      · dsimp [br]; ring
      · rfl
    leibniz_lie := fun u v w ↦ ext fun i ↦ by
      change br u.toEuclidean (br v.toEuclidean w.toEuclidean) i =
        br (br u.toEuclidean v.toEuclidean) w.toEuclidean i +
        br v.toEuclidean (br u.toEuclidean w.toEuclidean) i
      fin_cases i <;> · dsimp [br]; ring
    exists_norm_lie_le := PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

/-- Inner product Lie algebra structure on `MeeksPerez3 α β`. -/
instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ (MeeksPerez3 α β) :=
  let instIPS : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)) := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c u v ↦ ext fun i ↦ by
      fin_cases i
      · change (1 + α) * (u.toEuclidean 2 * (c * v.toEuclidean 0) -
            u.toEuclidean 0 * (c * v.toEuclidean 2)) +
            (1 - α) * β * (u.toEuclidean 1 * (c * v.toEuclidean 2) -
            u.toEuclidean 2 * (c * v.toEuclidean 1)) =
          c * ((1 + α) * (u.toEuclidean 2 * v.toEuclidean 0 -
            u.toEuclidean 0 * v.toEuclidean 2) +
            (1 - α) * β * (u.toEuclidean 1 * v.toEuclidean 2 -
            u.toEuclidean 2 * v.toEuclidean 1)); ring
      · change (1 + α) * β * (u.toEuclidean 2 * (c * v.toEuclidean 0) -
            u.toEuclidean 0 * (c * v.toEuclidean 2)) +
            (α - 1) * (u.toEuclidean 1 * (c * v.toEuclidean 2) -
            u.toEuclidean 2 * (c * v.toEuclidean 1)) =
          c * ((1 + α) * β * (u.toEuclidean 2 * v.toEuclidean 0 -
            u.toEuclidean 0 * v.toEuclidean 2) +
            (α - 1) * (u.toEuclidean 1 * v.toEuclidean 2 -
            u.toEuclidean 2 * v.toEuclidean 1)); ring
      · change (0 : ℝ) = c * 0; ring }

/-- Canonical linear isometry between `MeeksPerez3 α β` and `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanEquiv (α β : ℝ) : MeeksPerez3 α β ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    MeeksPerez3 α β ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).isometryOfInner fun _ _ ↦ rfl

/-- Finite-dimensionality of `MeeksPerez3 α β`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (MeeksPerez3 α β) :=
  (euclideanEquiv α β).symm.toLinearEquiv.finiteDimensional

/-- Nontriviality of `MeeksPerez3 α β`. -/
instance instNontrivial : Nontrivial (MeeksPerez3 α β) :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 3)))

@[simp] theorem toEuclidean_zero (i : Fin 3) : (0 : MeeksPerez3 α β).toEuclidean i = 0 := rfl

@[simp] theorem toEuclidean_add (u v : MeeksPerez3 α β) (i : Fin 3) :
    (u + v).toEuclidean i = u.toEuclidean i + v.toEuclidean i := rfl

@[simp] theorem toEuclidean_smul (c : ℝ) (u : MeeksPerez3 α β) (i : Fin 3) :
    (c • u).toEuclidean i = c * u.toEuclidean i := rfl

@[simp] theorem toEuclidean_lie_zero (u v : MeeksPerez3 α β) :
    (⁅u, v⁆ : MeeksPerez3 α β).toEuclidean 0 =
      (1 + α) * (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) +
      (1 - α) * β * (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1) := rfl

@[simp] theorem toEuclidean_lie_one (u v : MeeksPerez3 α β) :
    (⁅u, v⁆ : MeeksPerez3 α β).toEuclidean 1 =
      (1 + α) * β * (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) +
      (α - 1) * (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1) := rfl

@[simp] theorem toEuclidean_lie_two (u v : MeeksPerez3 α β) :
    (⁅u, v⁆ : MeeksPerez3 α β).toEuclidean 2 = 0 := rfl

/-- The standard orthonormal basis of `MeeksPerez3 α β`. -/
def stdBasis (α β : ℝ) : OrthonormalBasis (Fin 3) ℝ (MeeksPerez3 α β) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map (euclideanEquiv α β).symm

@[simp]
theorem toEuclidean_stdBasis (α β : ℝ) (i j : Fin 3) :
    (stdBasis α β i).toEuclidean j = if j = i then 1 else 0 := by
  rw [stdBasis, OrthonormalBasis.map_apply]
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = if j = i then 1 else 0
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]

/-- The standard orthonormal basis of `MeeksPerez3 α β` is a Meeks--Pérez basis. -/
theorem isMeeksPerezBasis (α β : ℝ) : IsMeeksPerezBasis (stdBasis α β) α β := by
  refine ⟨?_, ?_, ?_⟩ <;> · refine ext fun i ↦ ?_; fin_cases i <;> simp

/-- Every `MeeksPerez3 α β` is non-unimodular. -/
theorem not_isUnimodular (α β : ℝ) : ¬ IsUnimodular ℝ (MeeksPerez3 α β) :=
  (isMeeksPerezBasis α β).not_isUnimodular

/-- Dimension of `MeeksPerez3 α β`. -/
theorem finrank (α β : ℝ) : Module.finrank ℝ (MeeksPerez3 α β) = 3 :=
  (euclideanEquiv α β).toLinearEquiv.finrank_eq.trans
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

/-- In `MeeksPerez3 α β`, $\mathrm{tr}(\mathrm{ad}_u) = 2 u_2$. -/
theorem traceAd_eq (α β : ℝ) (u : MeeksPerez3 α β) :
    traceAd ℝ (MeeksPerez3 α β) u = 2 * u.toEuclidean 2 := by
  rw [(isMeeksPerezBasis α β).traceAd_apply]
  change 2 * ⟪(stdBasis α β 2).toEuclidean, u.toEuclidean⟫ = 2 * u.toEuclidean 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp

end MeeksPerez3

section Classification

private def inv2 (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Q.det⁻¹ • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => Q 1 1
    | 0, 1 => -Q 0 1
    | 1, 0 => -Q 1 0
    | 1, 1 => Q 0 0

private theorem mul_inv2 {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) : Q * inv2 Q = 1 := by
  ext i j; rw [Matrix.det_fin_two] at hQ
  fin_cases i <;> fin_cases j <;>
    simp only [inv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Matrix.det_fin_two] <;> dsimp
  · rw [show Q 0 0 * ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * Q 1 1) +
        Q 0 1 * ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * -Q 1 0) =
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ by ring,
      mul_inv_cancel₀ hQ]
  · ring
  · ring
  · rw [show Q 1 0 * ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * -Q 0 1) +
        Q 1 1 * ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * Q 0 0) =
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ by ring,
      mul_inv_cancel₀ hQ]

private theorem inv2_mul {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) : inv2 Q * Q = 1 := by
  ext i j; rw [Matrix.det_fin_two] at hQ
  fin_cases i <;> fin_cases j <;>
    simp only [inv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Matrix.det_fin_two] <;> dsimp
  · rw [show (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * Q 1 1 * Q 0 0 +
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * -Q 0 1 * Q 1 0 =
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ by ring,
      mul_inv_cancel₀ hQ]
  · ring
  · ring
  · rw [show (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * -Q 1 0 * Q 0 1 +
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ * Q 0 0 * Q 1 1 =
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)⁻¹ by ring,
      mul_inv_cancel₀ hQ]

private def companion2 (D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with | 0, 0 => 0 | 0, 1 => -D | 1, 0 => 1 | 1, 1 => 2

private theorem exists_companion_conj {α β : ℝ} (h : (α, β) ≠ (0, 0)) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 ∧
      meeksPerezMatrix α β * Q = Q * companion2 ((1 - α ^ 2) * (1 + β ^ 2)) := by
  let M := meeksPerezMatrix α β
  have hv_ex : ∃ v : Fin 2 → ℝ, v 0 * (M.mulVec v 1) - (M.mulVec v 0) * v 1 ≠ 0 := by
    by_cases h1 : (1 + α) * β ≠ 0
    · exact ⟨![1, 0], by simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1⟩
    · by_cases h2 : (1 - α) * β ≠ 0
      · refine ⟨![0, 1], ?_⟩
        simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, meeksPerezMatrix_zero_one]
        intro h0; exact h2 (by linarith)
      · refine ⟨![1, 1], ?_⟩
        push Not at h1 h2
        have hβ0 : β = 0 := by linarith
        have hα0 : α ≠ 0 := fun hα ↦ h (Prod.ext hα hβ0)
        simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, meeksPerezMatrix_zero_zero, meeksPerezMatrix_zero_one,
          meeksPerezMatrix_one_zero, meeksPerezMatrix_one_one, hβ0]
        intro hzero; exact hα0 (by linarith)
  obtain ⟨v, hv⟩ := hv_ex
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦
    match j with | 0 => v i | 1 => M.mulVec v i
  refine ⟨Q, ?_, ?_⟩
  · simpa only [Matrix.det_fin_two, Q, Matrix.of_apply] using hv
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [M, Q, companion2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.mulVec, dotProduct]
        dsimp [meeksPerezMatrix]; ring

private def horizAct {α₁ β₁ α₂ β₂ : ℝ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (u : MeeksPerez3 α₁ β₁) : MeeksPerez3 α₂ β₂ :=
  MeeksPerez3.ofEuclidean (WithLp.toLp 2 ![
    P 0 0 * u.toEuclidean 0 + P 0 1 * u.toEuclidean 1,
    P 1 0 * u.toEuclidean 0 + P 1 1 * u.toEuclidean 1,
    u.toEuclidean 2])

private theorem horizAct_comp_id {α₁ β₁ α₂ β₂ : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : A * B = 1) (u : MeeksPerez3 α₁ β₁) :
    horizAct (α₁ := α₂) (β₁ := β₂) (α₂ := α₁) (β₂ := β₁) A
      (horizAct (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) B u) = u := by
  have he (i j : Fin 2) : (A * B) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hAB
  have h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 0
  have h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 1
  have h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 0
  have h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 1
  refine MeeksPerez3.ext fun i ↦ ?_
  fin_cases i
  · change A 0 0 * (B 0 0 * u.toEuclidean 0 + B 0 1 * u.toEuclidean 1) +
        A 0 1 * (B 1 0 * u.toEuclidean 0 + B 1 1 * u.toEuclidean 1) = u.toEuclidean 0
    linear_combination u.toEuclidean 0 * h00 + u.toEuclidean 1 * h01
  · change A 1 0 * (B 0 0 * u.toEuclidean 0 + B 0 1 * u.toEuclidean 1) +
        A 1 1 * (B 1 0 * u.toEuclidean 0 + B 1 1 * u.toEuclidean 1) = u.toEuclidean 1
    linear_combination u.toEuclidean 0 * h10 + u.toEuclidean 1 * h11
  · rfl

private def lieEquivOfConj {α₁ β₁ α₂ β₂ : ℝ} (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : P.det ≠ 0) (hconj : meeksPerezMatrix α₂ β₂ * P = P * meeksPerezMatrix α₁ β₁) :
    MeeksPerez3 α₁ β₁ ≃ₗ⁅ℝ⁆ MeeksPerez3 α₂ β₂ where
  toFun := horizAct P
  invFun := horizAct (inv2 P)
  left_inv := horizAct_comp_id (inv2_mul hP)
  right_inv := horizAct_comp_id (mul_inv2 hP)
  map_add' u v := MeeksPerez3.ext fun i ↦ by
    fin_cases i
    · change P 0 0 * (u.toEuclidean 0 + v.toEuclidean 0) +
          P 0 1 * (u.toEuclidean 1 + v.toEuclidean 1) =
        (P 0 0 * u.toEuclidean 0 + P 0 1 * u.toEuclidean 1) +
          (P 0 0 * v.toEuclidean 0 + P 0 1 * v.toEuclidean 1)
      ring
    · change P 1 0 * (u.toEuclidean 0 + v.toEuclidean 0) +
          P 1 1 * (u.toEuclidean 1 + v.toEuclidean 1) =
        (P 1 0 * u.toEuclidean 0 + P 1 1 * u.toEuclidean 1) +
          (P 1 0 * v.toEuclidean 0 + P 1 1 * v.toEuclidean 1)
      ring
    · rfl
  map_smul' c u := MeeksPerez3.ext fun i ↦ by
    fin_cases i
    · change P 0 0 * (c * u.toEuclidean 0) + P 0 1 * (c * u.toEuclidean 1) =
        c * (P 0 0 * u.toEuclidean 0 + P 0 1 * u.toEuclidean 1)
      ring
    · change P 1 0 * (c * u.toEuclidean 0) + P 1 1 * (c * u.toEuclidean 1) =
        c * (P 1 0 * u.toEuclidean 0 + P 1 1 * u.toEuclidean 1)
      ring
    · rfl
  map_lie' {u v} := by
    have hce (i j : Fin 2) :
        (meeksPerezMatrix α₂ β₂ * P) i j = (P * meeksPerezMatrix α₁ β₁) i j :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hconj
    have hc00 : (1 + α₂) * P 0 0 + -(1 - α₂) * β₂ * P 1 0 =
        P 0 0 * (1 + α₁) + P 0 1 * ((1 + α₁) * β₁) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hce 0 0
    have hc01 : (1 + α₂) * P 0 1 + -(1 - α₂) * β₂ * P 1 1 =
        P 0 0 * (-(1 - α₁) * β₁) + P 0 1 * (1 - α₁) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hce 0 1
    have hc10 : (1 + α₂) * β₂ * P 0 0 + (1 - α₂) * P 1 0 =
        P 1 0 * (1 + α₁) + P 1 1 * ((1 + α₁) * β₁) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hce 1 0
    have hc11 : (1 + α₂) * β₂ * P 0 1 + (1 - α₂) * P 1 1 =
        P 1 0 * (-(1 - α₁) * β₁) + P 1 1 * (1 - α₁) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hce 1 1
    refine MeeksPerez3.ext fun i ↦ ?_
    fin_cases i
    · change P 0 0 * (⁅u, v⁆ : MeeksPerez3 α₁ β₁).toEuclidean 0 +
          P 0 1 * (⁅u, v⁆ : MeeksPerez3 α₁ β₁).toEuclidean 1 =
          (⁅horizAct P u, horizAct P v⁆ : MeeksPerez3 α₂ β₂).toEuclidean 0
      simp only [MeeksPerez3.toEuclidean_lie_zero, MeeksPerez3.toEuclidean_lie_one]
      have hu0 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 0 =
          P 0 0 * u.toEuclidean 0 + P 0 1 * u.toEuclidean 1 := rfl
      have hu1 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 1 =
          P 1 0 * u.toEuclidean 0 + P 1 1 * u.toEuclidean 1 := rfl
      have hu2 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 2 = u.toEuclidean 2 := rfl
      have hv0 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 0 =
          P 0 0 * v.toEuclidean 0 + P 0 1 * v.toEuclidean 1 := rfl
      have hv1 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 1 =
          P 1 0 * v.toEuclidean 0 + P 1 1 * v.toEuclidean 1 := rfl
      have hv2 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 2 = v.toEuclidean 2 := rfl
      rw [hu0, hu1, hu2, hv0, hv1, hv2]
      linear_combination
        -(u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) * hc00 -
        (u.toEuclidean 2 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 2) * hc01
    · change P 1 0 * (⁅u, v⁆ : MeeksPerez3 α₁ β₁).toEuclidean 0 +
          P 1 1 * (⁅u, v⁆ : MeeksPerez3 α₁ β₁).toEuclidean 1 =
          (⁅horizAct P u, horizAct P v⁆ : MeeksPerez3 α₂ β₂).toEuclidean 1
      simp only [MeeksPerez3.toEuclidean_lie_zero, MeeksPerez3.toEuclidean_lie_one]
      have hu0 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 0 =
          P 0 0 * u.toEuclidean 0 + P 0 1 * u.toEuclidean 1 := rfl
      have hu1 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 1 =
          P 1 0 * u.toEuclidean 0 + P 1 1 * u.toEuclidean 1 := rfl
      have hu2 : (horizAct (α₂ := α₂) (β₂ := β₂) P u).toEuclidean 2 = u.toEuclidean 2 := rfl
      have hv0 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 0 =
          P 0 0 * v.toEuclidean 0 + P 0 1 * v.toEuclidean 1 := rfl
      have hv1 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 1 =
          P 1 0 * v.toEuclidean 0 + P 1 1 * v.toEuclidean 1 := rfl
      have hv2 : (horizAct (α₂ := α₂) (β₂ := β₂) P v).toEuclidean 2 = v.toEuclidean 2 := rfl
      rw [hu0, hu1, hu2, hv0, hv1, hv2]
      linear_combination
        -(u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) * hc10 -
        (u.toEuclidean 2 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 2) * hc11
    · rfl

/-- **Complete Lie algebra isomorphism invariant for 3D non-unimodular Lie algebras.** For
$(\alpha_1, \beta_1) \ne (0, 0)$ and $(\alpha_2, \beta_2) \ne (0, 0)$, the non-unimodular Lie
algebras `MeeksPerez3 α₁ β₁` and `MeeksPerez3 α₂ β₂` are isomorphic if and only if their
Meeks--Pérez matrices have equal determinant:
$$(1 - \alpha_1^2)(1 + \beta_1^2) = (1 - \alpha_2^2)(1 + \beta_2^2).$$ -/
theorem nonunimodular_lieEquiv_iff_det_eq {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : (α₁, β₁) ≠ (0, 0)) (h₂ : (α₂, β₂) ≠ (0, 0)) :
    Nonempty (MeeksPerez3 α₁ β₁ ≃ₗ⁅ℝ⁆ MeeksPerez3 α₂ β₂) ↔
      (1 - α₁ ^ 2) * (1 + β₁ ^ 2) = (1 - α₂ ^ 2) * (1 + β₂ ^ 2) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · have hcoord2 (u : MeeksPerez3 α₁ β₁) : (φ u).toEuclidean 2 = u.toEuclidean 2 := by
      have ht := φ.traceAd_apply u
      rw [MeeksPerez3.traceAd_eq, MeeksPerez3.traceAd_eq] at ht; linarith
    have hcoord2_symm (w : MeeksPerez3 α₂ β₂) : (φ.symm w).toEuclidean 2 = w.toEuclidean 2 := by
      have h := hcoord2 (φ.symm w); rw [φ.apply_symm_apply] at h; exact h.symm
    let e₁ := MeeksPerez3.stdBasis α₁ β₁; let e₂ := MeeksPerez3.stdBasis α₂ β₂
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (φ (e₁ j.castSucc)).toEuclidean i.castSucc
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (φ.symm (e₂ j.castSucc)).toEuclidean i.castSucc
    have hPQ : P * Q = 1 := by
      ext i j
      have hsymm_eq : φ.symm (e₂ j.castSucc) = Q 0 j • e₁ 0 + Q 1 j • e₁ 1 := by
        refine MeeksPerez3.ext fun k ↦ ?_
        have hk2 : (φ.symm (e₂ j.castSucc)).toEuclidean 2 = 0 := by
          rw [hcoord2_symm]; fin_cases j <;> simp [e₂]
        fin_cases k <;> simp [Q, e₁, hk2]
      have hphi := congrArg (fun x : MeeksPerez3 α₂ β₂ ↦ x.toEuclidean i.castSucc)
        (by rw [← hsymm_eq, φ.apply_symm_apply] : φ (Q 0 j • e₁ 0 + Q 1 j • e₁ 1) = e₂ j.castSucc)
      rw [map_add, map_smul, map_smul, MeeksPerez3.toEuclidean_add, MeeksPerez3.toEuclidean_smul,
        MeeksPerez3.toEuclidean_smul] at hphi
      simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Matrix.of_apply, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.one_apply]
      rw [show Q 0 j * (φ (e₁ 0)).toEuclidean i.castSucc +
            Q 1 j * (φ (e₁ 1)).toEuclidean i.castSucc =
            (φ (e₁ 0)).toEuclidean i.castSucc * Q 0 j +
            (φ (e₁ 1)).toEuclidean i.castSucc * Q 1 j by ring] at hphi
      rw [hphi]; fin_cases i <;> fin_cases j <;> simp [e₂]
    have hPdet : P.det ≠ 0 := fun h0 ↦ by
      have h1 : (P * Q).det = 1 := by rw [hPQ, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    have hconj : meeksPerezMatrix α₂ β₂ * P = P * meeksPerezMatrix α₁ β₁ := by
      ext i j
      have hlie := congrArg (fun x : MeeksPerez3 α₂ β₂ ↦ x.toEuclidean i.castSucc)
        (φ.map_lie (e₁ 2) (e₁ j.castSucc))
      have he1_2_coord : (φ (e₁ 2)).toEuclidean 2 = 1 := by rw [hcoord2]; simp [e₁]
      have he1_j_coord : (φ (e₁ j.castSucc)).toEuclidean 2 = 0 := by
        rw [hcoord2]; fin_cases j <;> simp [e₁]
      have hlhs : φ ⁅e₁ 2, e₁ j.castSucc⁆ =
          meeksPerezMatrix α₁ β₁ 0 j • φ (e₁ 0) + meeksPerezMatrix α₁ β₁ 1 j • φ (e₁ 1) := by
        have hbr : ⁅e₁ 2, e₁ j.castSucc⁆ =
            meeksPerezMatrix α₁ β₁ 0 j • e₁ 0 + meeksPerezMatrix α₁ β₁ 1 j • e₁ 1 := by
          fin_cases j
          · exact (MeeksPerez3.isMeeksPerezBasis α₁ β₁).lie_two_zero
          · exact (MeeksPerez3.isMeeksPerezBasis α₁ β₁).lie_two_one
        rw [hbr, map_add, map_smul, map_smul]
      rw [hlhs, MeeksPerez3.toEuclidean_add, MeeksPerez3.toEuclidean_smul,
        MeeksPerez3.toEuclidean_smul] at hlie
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;>
        · dsimp [P, meeksPerezMatrix] at hlie ⊢
          rw [he1_2_coord, he1_j_coord] at hlie
          linarith
    have hdet_eq : (meeksPerezMatrix α₂ β₂).det * P.det = P.det * (meeksPerezMatrix α₁ β₁).det := by
      rw [← Matrix.det_mul, hconj, Matrix.det_mul]
    have hmdet : (meeksPerezMatrix α₁ β₁).det = (meeksPerezMatrix α₂ β₂).det :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hPdet)
    rwa [meeksPerezMatrix_det, meeksPerezMatrix_det] at hmdet
  · obtain ⟨Q₁, hQ₁det, hQ₁⟩ := exists_companion_conj h₁
    obtain ⟨Q₂, hQ₂det, hQ₂⟩ := exists_companion_conj h₂
    let P := Q₂ * inv2 Q₁
    have hPdet : P.det ≠ 0 := by
      have h1 : (Q₁ * inv2 Q₁).det = 1 := by rw [mul_inv2 hQ₁det, Matrix.det_one]
      rw [Matrix.det_mul] at h1
      rw [Matrix.det_mul]; exact mul_ne_zero hQ₂det (right_ne_zero_of_mul_eq_one h1)
    have hconj : meeksPerezMatrix α₂ β₂ * P = P * meeksPerezMatrix α₁ β₁ := by
      calc
        meeksPerezMatrix α₂ β₂ * (Q₂ * inv2 Q₁)
            = (meeksPerezMatrix α₂ β₂ * Q₂) * inv2 Q₁ := by rw [Matrix.mul_assoc]
        _ = (Q₂ * companion2 ((1 - α₂ ^ 2) * (1 + β₂ ^ 2))) * inv2 Q₁ := by rw [hQ₂]
        _ = Q₂ * (companion2 ((1 - α₁ ^ 2) * (1 + β₁ ^ 2)) * inv2 Q₁) := by
          rw [hdet, Matrix.mul_assoc]
        _ = Q₂ * ((inv2 Q₁ * Q₁) * companion2 ((1 - α₁ ^ 2) * (1 + β₁ ^ 2)) * inv2 Q₁) := by
          rw [inv2_mul hQ₁det, Matrix.one_mul]
        _ = Q₂ * (inv2 Q₁ * (Q₁ * companion2 ((1 - α₁ ^ 2) * (1 + β₁ ^ 2))) * inv2 Q₁) := by
          simp only [Matrix.mul_assoc]
        _ = Q₂ * (inv2 Q₁ * (meeksPerezMatrix α₁ β₁ * Q₁) * inv2 Q₁) := by rw [← hQ₁]
        _ = Q₂ * (inv2 Q₁ * meeksPerezMatrix α₁ β₁ * (Q₁ * inv2 Q₁)) := by
          simp only [Matrix.mul_assoc]
        _ = (Q₂ * inv2 Q₁) * meeksPerezMatrix α₁ β₁ := by
          rw [mul_inv2 hQ₁det, Matrix.mul_one, Matrix.mul_assoc]
    exact ⟨lieEquivOfConj P hPdet hconj⟩

/-- Sharpness of the non-scalar hypothesis in `nonunimodular_lieEquiv_iff_det_eq`: although
`meeksPerezMatrix 0 0` and `meeksPerezMatrix (3 / 5) (3 / 4)` both have determinant $1$,
`MeeksPerez3 0 0` and `MeeksPerez3 (3 / 5) (3 / 4)` are not isomorphic as Lie algebras. -/
theorem not_nonempty_lieEquiv_zero_zero_three_fifths :
    ¬ Nonempty (MeeksPerez3 0 0 ≃ₗ⁅ℝ⁆ MeeksPerez3 (3 / 5) (3 / 4)) := by
  rintro ⟨φ⟩
  have hcoord2 (u : MeeksPerez3 0 0) : (φ u).toEuclidean 2 = u.toEuclidean 2 := by
    have ht := φ.traceAd_apply u
    rw [MeeksPerez3.traceAd_eq, MeeksPerez3.traceAd_eq] at ht; linarith
  let e₀ := MeeksPerez3.stdBasis 0 0; let e₁ := MeeksPerez3.stdBasis (3 / 5) (3 / 4)
  have hbr0 (u : MeeksPerez3 0 0) (hu : u.toEuclidean 2 = 0) : ⁅e₀ 2, u⁆ = u :=
    MeeksPerez3.ext fun i ↦ by fin_cases i <;> simp [e₀, hu]
  have hact (w : MeeksPerez3 (3 / 5) (3 / 4)) (hw : w.toEuclidean 2 = 0) : ⁅e₁ 2, w⁆ = w := by
    have hu2 : (φ.symm w).toEuclidean 2 = 0 := by
      have h := hcoord2 (φ.symm w); rw [φ.apply_symm_apply, hw] at h; exact h.symm
    have hphi := φ.map_lie (e₀ 2) (φ.symm w)
    rw [hbr0 (φ.symm w) hu2, φ.apply_symm_apply] at hphi
    have h2 : (φ (e₀ 2)).toEuclidean 2 = 1 := by rw [hcoord2]; simp [e₀]
    have hdiff : ⁅φ (e₀ 2), w⁆ = ⁅e₁ 2, w⁆ :=
      MeeksPerez3.ext fun i ↦ by fin_cases i <;> simp [e₁, h2, hw]
    rw [hdiff] at hphi; exact hphi.symm
  have hbad := congrArg (fun x : MeeksPerez3 (3 / 5) (3 / 4) ↦ x.toEuclidean 0)
    (hact (e₁ 0) (by simp [e₁]))
  simp [e₁] at hbad

end Classification

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Hyperbolic 3-space witness `MeeksPerez3 0 0`: nontrivial, non-unimodular, constant sectional
curvature $-1$, and Ricci curvature $-2$ on every basis vector. -/
theorem meeksPerez3_hyperbolic_witness :
    Nontrivial (MeeksPerez3 0 0) ∧
    ¬ IsUnimodular ℝ (MeeksPerez3 0 0) ∧
    metricSectionalNum (MeeksPerez3.stdBasis 0 0 0) (MeeksPerez3.stdBasis 0 0 1) = -1 ∧
    metricRicci (MeeksPerez3.stdBasis 0 0 0) (MeeksPerez3.stdBasis 0 0 0) = -2 :=
  ⟨inferInstance, MeeksPerez3.not_isUnimodular 0 0,
    (MeeksPerez3.isMeeksPerezBasis 0 0).metricSectionalNum_of_alpha_zero (by decide),
    (MeeksPerez3.isMeeksPerezBasis 0 0).metricRicci_of_alpha_zero 0⟩

/-- Generic diagonal non-unimodular witness `MeeksPerez3 2 0`: determinant $-3$ and sectional
curvature $K(e_0, e_1) = 3$. -/
theorem meeksPerez3_diag_witness :
    Nontrivial (MeeksPerez3 2 0) ∧
    (meeksPerezMatrix 2 0).det = -3 ∧
    metricSectionalNum (MeeksPerez3.stdBasis 2 0 0) (MeeksPerez3.stdBasis 2 0 1) = 3 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [meeksPerezMatrix_det]; norm_num
  · rw [(MeeksPerez3.isMeeksPerezBasis 2 0).metricSectionalNum_zero_one]; norm_num

/-- Generic non-diagonal non-unimodular witness `MeeksPerez3 2 1`: determinant $-6$ and Ricci
eigenvalue $\mathrm{Ric}(e_2, e_2) = -18$. -/
theorem meeksPerez3_generic_witness :
    Nontrivial (MeeksPerez3 2 1) ∧
    (meeksPerezMatrix 2 1).det = -6 ∧
    metricRicci (MeeksPerez3.stdBasis 2 1 2) (MeeksPerez3.stdBasis 2 1 2) = -18 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [meeksPerezMatrix_det]; norm_num
  · rw [(MeeksPerez3.isMeeksPerezBasis 2 1).metricRicci_two_two]; norm_num

/-- Sharpness of non-unimodularity: no unimodular `Milnor3` model admits a Meeks--Pérez basis. -/
theorem not_exists_isMeeksPerezBasis_milnor3 (l₁ l₂ l₃ : ℝ) :
    ¬ ∃ (e : OrthonormalBasis (Fin 3) ℝ (Milnor3 l₁ l₂ l₃)) (α β : ℝ),
        IsMeeksPerezBasis e α β := by
  rintro ⟨e, α, β, he⟩
  exact he.not_isUnimodular inferInstance

end Witnesses

end LieAlgebra
