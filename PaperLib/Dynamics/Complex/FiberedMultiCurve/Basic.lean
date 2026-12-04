module

public import PaperLib.Dynamics.Circle.MapLift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Fibered Dynamics over the Circle and Invariant Multi-Curves

Foundational theory of continuous fibered polynomial and holomorphic skew-product dynamics over
rotations of the additive unit circle $\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`):

1. **Circle coverings and continuous fibered polynomials**: $n$-fold circle covering
   $\Pi_n(\theta, z) = (n \cdot \theta, z)$ (`PaperLib.Dynamics.circleCovering`,
   `PaperLib.Dynamics.fibredCovering`), bounded-degree continuous polynomial families
   `PaperLib.Dynamics.IsContinuousFibredPoly`, and skew-product maps
   `PaperLib.Dynamics.fibredPolySkew`.
2. **Simple closed curves, invariant curves, and multipliers**:
   `PaperLib.Dynamics.IsSimpleClosedCurve`, `PaperLib.Dynamics.IsInvariantCurve`,
   `PaperLib.Dynamics.IsInvariantFibredSection`, Haar log-derivative integrability
   `PaperLib.Dynamics.HasIntegrableCurveMultiplier`, guarded multiplier
   `PaperLib.Dynamics.curveMultiplier`, and dynamical regimes
   (`PaperLib.Dynamics.IsAttractingInvariantCurve`, `PaperLib.Dynamics.IsRepellingInvariantCurve`,
   `PaperLib.Dynamics.IsIndifferentInvariantCurve`,
   `PaperLib.Dynamics.IsSuperAttractingInvariantCurve`).
3. **Multi-curves, unfoldings, deck lifts, and Lagrange interpolation**: $n$-curves
   (`PaperLib.Dynamics.IsMultiCurve`) and $(p, n)$-curves (`PaperLib.Dynamics.IsPNMultiCurve`),
   concatenated branch parametrizations (`PaperLib.Dynamics.multiCurveBranch`), exact $n$-point
   fiber cardinality, unique base-point unfolding curves (`PaperLib.Dynamics.unfoldingCurve`),
   deck-shifted lifts `PaperLib.Dynamics.liftedFibredSkew` commuting with $\Pi_n$, dynamically
   invariant multi-curves (`PaperLib.Dynamics.IsInvariantMultiCurve`), and degree-$(n - 1)$
   Lagrange interpolation fibered polynomials (`PaperLib.Dynamics.lagrangeFibredPoly`).

## Main declarations

- `PaperLib.Dynamics.circleCovering`, `PaperLib.Dynamics.fibredCovering`,
  `PaperLib.Dynamics.IsContinuousFibredPoly`, `PaperLib.Dynamics.fibredPolySkew`
- `PaperLib.Dynamics.IsSimpleClosedCurve`, `PaperLib.Dynamics.IsInvariantCurve`,
  `PaperLib.Dynamics.IsInvariantFibredSection`, `PaperLib.Dynamics.curveMultiplier`,
  `PaperLib.Dynamics.IsAttractingInvariantCurve`, `PaperLib.Dynamics.IsRepellingInvariantCurve`,
  `PaperLib.Dynamics.IsIndifferentInvariantCurve`,
  `PaperLib.Dynamics.IsSuperAttractingInvariantCurve`
- `PaperLib.Dynamics.multiCurveMap`, `PaperLib.Dynamics.multiCurveSet`,
  `PaperLib.Dynamics.IsMultiCurve`, `PaperLib.Dynamics.IsPNMultiCurve`,
  `PaperLib.Dynamics.unfoldingCurve`, `PaperLib.Dynamics.multiCurveBranch`,
  `PaperLib.Dynamics.liftedStepAngle`, `PaperLib.Dynamics.liftedFibredSkew`,
  `PaperLib.Dynamics.IsInvariantMultiCurve`, `PaperLib.Dynamics.lagrangeFibredPoly`

## References

- John Milnor, *Dynamics in One Complex Variable*, Vieweg+Teubner Verlag, 2000,
  DOI `10.1007/978-3-663-08092-3`.
- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, DOI `10.1017/cbo9780511809187`.
- Olivier Sester, *Hyperbolicité des polynômes fibrés*, Bulletin de la Société mathématique de
  France **127** (1999), 393–428, DOI `10.24033/bsmf.2354`.
- Tobias H. Jäger and Jaroslav Stark, *Towards a classification for quasiperiodically forced
  circle homeomorphisms*, Journal of the London Mathematical Society **73** (2006), 727–744,
  DOI `10.1112/s0024610706022782`.
-/

public section

open Filter Function MeasureTheory Polynomial Set Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

private lemma coe_add_int (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x + (k : ℝ)) x).mpr ⟨k, by ring⟩

private lemma coe_add_nat (x : ℝ) (n : ℕ) :
    ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  coe_add_int x n

private lemma fin_sub_eq_mul_imp {n : ℕ} {k₁ k₂ : Fin n} {m : ℤ}
    (h : (k₁ : ℤ) - (k₂ : ℤ) = (n : ℤ) * m) : k₁ = k₂ := by
  have hn₀ : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero] at h
    exact Fin.ext (by omega)
  · rcases (by omega : (1 : ℤ) ≤ m ∨ m ≤ -1) with hm1 | hm1
    · have hmul : (n : ℤ) ≤ (n : ℤ) * m := by
        simpa using mul_le_mul_of_nonneg_left hm1 hn₀
      omega
    · have hmul : (n : ℤ) * m ≤ -(n : ℤ) := by
        simpa using mul_le_mul_of_nonneg_left hm1 hn₀
      omega

private lemma continuous_finset_sum {X ι M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Circle coverings and continuous fibered polynomials -/

section CoveringsAndPolynomials

/-- The $n$-fold covering endomorphism $\theta \mapsto n \cdot \theta$ on `UnitAddCircle`. -/
@[expose]
def circleCovering (n : ℕ) (θ : UnitAddCircle) : UnitAddCircle := n • θ

/-- Evaluation of `PaperLib.Dynamics.circleCovering`. -/
@[grind =]
lemma circleCovering_apply (n : ℕ) (θ : UnitAddCircle) : circleCovering n θ = n • θ := rfl

/-- On real representatives, `circleCovering n` multiplies by `n`. -/
@[simp]
lemma circleCovering_coe (n : ℕ) (t : ℝ) :
    circleCovering n (t : UnitAddCircle) = (((n : ℝ) * t : ℝ) : UnitAddCircle) := by
  rw [circleCovering_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Continuity of `PaperLib.Dynamics.circleCovering`. -/
theorem continuous_circleCovering (n : ℕ) : Continuous (circleCovering n) :=
  continuous_nsmul n

/-- Surjectivity of `PaperLib.Dynamics.circleCovering` for `1 ≤ n`. -/
theorem surjective_circleCovering {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (circleCovering n) := by
  intro θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨((t / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  rw [circleCovering_coe, mul_div_cancel₀ _ hn0]

/-- `PaperLib.Dynamics.circleCovering n` is an open map for `1 ≤ n`. -/
theorem isOpenMap_circleCovering {n : ℕ} (hn : 1 ≤ n) : IsOpenMap (circleCovering n) := by
  intro U hU
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : Topology.IsQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isQuotientMap_mk _
  rw [← hq.isCoinducing.isOpen_preimage]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (circleCovering n '' U) =
      ⋃ k : ℤ, (fun x : ℝ ↦ (((x + (k : ℝ)) / (n : ℝ) : ℝ) : UnitAddCircle)) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective u
      rw [circleCovering_coe] at hux
      obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((n : ℝ) * y) x).mp hux
      refine ⟨k, ?_⟩
      have hy : (x + (k : ℝ)) / (n : ℝ) = y := by
        have hk' : x = (n : ℝ) * y - (k : ℝ) := by linarith
        rw [hk']
        field_simp [hn0]
        ring
      rwa [hy]
    · rintro ⟨k, hk⟩
      refine ⟨(((x + (k : ℝ)) / (n : ℝ) : ℝ) : UnitAddCircle), hk, ?_⟩
      rw [circleCovering_coe, mul_div_cancel₀ _ hn0, coe_add_int]
  rw [hpre]
  exact isOpen_iUnion fun k ↦ hU.preimage (by fun_prop)

/-- Every point of `UnitAddCircle` has `n` preimages under `circleCovering n` (`1 ≤ n`). -/
theorem preimage_circleCovering_eq_range {n : ℕ} (hn : 1 ≤ n) (θ₀ : UnitAddCircle) :
    circleCovering n ⁻¹' {circleCovering n θ₀} =
      Set.range (fun k : Fin n ↦ θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
  ext θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [mem_preimage, mem_singleton_iff, mem_range, circleCovering_coe]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((n : ℝ) * t)
      ((n : ℝ) * t₀)).mp h
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    let r : ℤ := m % (n : ℤ)
    let q : ℤ := m / (n : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg m hn_pos.ne'
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m hn_pos
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hr_nonneg
    have hm_decomp : (m : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
      have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
      exact_mod_cast hdiv.symm
    have ht_eq : t = (t₀ + (r : ℝ) / (n : ℝ)) + (q : ℝ) := by
      field_simp [hn0]
      linarith
    rw [hr_cast, ← AddCircle.coe_add, ht_eq, coe_add_int]
  · rintro ⟨k, hkt⟩
    rw [← circleCovering_coe n t, ← hkt, circleCovering_apply, nsmul_add,
      ← circleCovering_apply n (t₀ : UnitAddCircle), circleCovering_coe,
      ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn0, ← AddCircle.coe_add,
      coe_add_nat]

/-- The $n$-fold covering map $\Pi_n(\theta, z) = (n \cdot \theta, z)$ on
`UnitAddCircle × ℂ`. -/
@[expose]
def fibredCovering (n : ℕ) (p : UnitAddCircle × ℂ) : UnitAddCircle × ℂ :=
  (circleCovering n p.1, p.2)

/-- Evaluation of `PaperLib.Dynamics.fibredCovering`. -/
@[grind =]
lemma fibredCovering_apply (n : ℕ) (p : UnitAddCircle × ℂ) :
    fibredCovering n p = (circleCovering n p.1, p.2) := rfl

/-- Continuity of `PaperLib.Dynamics.fibredCovering`. -/
theorem continuous_fibredCovering (n : ℕ) : Continuous (fibredCovering n) :=
  (continuous_circleCovering n).fst'.prodMk continuous_snd

/-- Surjectivity of `PaperLib.Dynamics.fibredCovering` for `1 ≤ n`. -/
theorem surjective_fibredCovering {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (fibredCovering n) :=
  (surjective_circleCovering hn).prodMap Function.surjective_id

/-- `PaperLib.Dynamics.fibredCovering n` is an open map for `1 ≤ n`. -/
theorem isOpenMap_fibredCovering {n : ℕ} (hn : 1 ≤ n) : IsOpenMap (fibredCovering n) :=
  (isOpenMap_circleCovering hn).prodMap IsOpenMap.id

/-- A family of complex polynomials $p : \mathbb{T}^1 \to \mathbb{C}[X]$ is a continuous fibered
polynomial if its degree is uniformly bounded and every coefficient
$\theta \mapsto \mathrm{coeff}(p(\theta), k)$ is continuous on $\mathbb{T}^1$. -/
@[expose]
def IsContinuousFibredPoly (p : UnitAddCircle → ℂ[X]) : Prop :=
  (∃ D : ℕ, ∀ θ : UnitAddCircle, (p θ).natDegree ≤ D) ∧
    ∀ k : ℕ, Continuous fun θ : UnitAddCircle ↦ (p θ).coeff k

/-- Characterization of `PaperLib.Dynamics.IsContinuousFibredPoly`. -/
@[grind =]
lemma isContinuousFibredPoly_iff {p : UnitAddCircle → ℂ[X]} :
    IsContinuousFibredPoly p ↔
      (∃ D : ℕ, ∀ θ : UnitAddCircle, (p θ).natDegree ≤ D) ∧
        ∀ k : ℕ, Continuous fun θ : UnitAddCircle ↦ (p θ).coeff k := Iff.rfl

/-- Joint continuity of $(\theta, z) \mapsto p_\theta(z)$ for a continuous fibered polynomial. -/
theorem IsContinuousFibredPoly.continuous_eval {p : UnitAddCircle → ℂ[X]}
    (hp : IsContinuousFibredPoly p) :
    Continuous fun q : UnitAddCircle × ℂ ↦ (p q.1).eval q.2 := by
  obtain ⟨⟨D, hD⟩, hcoeff⟩ := hp
  have heq : (fun q : UnitAddCircle × ℂ ↦ (p q.1).eval q.2) =
      fun q ↦ ∑ k ∈ Finset.range (D + 1), (p q.1).coeff k * q.2 ^ k := by
    ext ⟨θ, z⟩
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hD θ)) z
  rw [heq]
  exact continuous_finset_sum _ _ fun k _ ↦
    ((hcoeff k).comp continuous_fst).mul (continuous_snd.pow k)

/-- Joint continuity of $(\theta, z) \mapsto p_\theta'(z)$ for a continuous fibered polynomial. -/
theorem IsContinuousFibredPoly.continuous_derivative_eval {p : UnitAddCircle → ℂ[X]}
    (hp : IsContinuousFibredPoly p) :
    Continuous fun q : UnitAddCircle × ℂ ↦ (Polynomial.derivative (p q.1)).eval q.2 := by
  obtain ⟨⟨D, hD⟩, hcoeff⟩ := hp
  have hderiv : IsContinuousFibredPoly (fun θ ↦ Polynomial.derivative (p θ)) := by
    refine ⟨⟨D, fun θ ↦
      ((Polynomial.natDegree_derivative_le (p θ)).trans (Nat.sub_le _ 1)).trans (hD θ)⟩,
      fun k ↦ ?_⟩
    simp_rw [Polynomial.coeff_derivative]
    exact (hcoeff (k + 1)).mul continuous_const
  exact hderiv.continuous_eval

/-- Pulling back a continuous fibered polynomial along `circleCovering n` preserves continuity. -/
theorem IsContinuousFibredPoly.comp_circleCovering {p : UnitAddCircle → ℂ[X]}
    (hp : IsContinuousFibredPoly p) (n : ℕ) :
    IsContinuousFibredPoly (fun θ ↦ p (circleCovering n θ)) :=
  ⟨⟨hp.1.choose, fun _ ↦ hp.1.choose_spec _⟩,
    fun k ↦ (hp.2 k).comp (continuous_circleCovering n)⟩

/-- Skew-product map $(\theta, z) \mapsto (\theta + \alpha, p_\theta(z))$ on
`UnitAddCircle × ℂ`. -/
@[expose]
noncomputable def fibredPolySkew (p : UnitAddCircle → ℂ[X]) (α : ℝ) (q : UnitAddCircle × ℂ) :
    UnitAddCircle × ℂ :=
  (circleRotation α q.1, (p q.1).eval q.2)

/-- Evaluation of `PaperLib.Dynamics.fibredPolySkew`. -/
@[grind =]
lemma fibredPolySkew_apply (p : UnitAddCircle → ℂ[X]) (α : ℝ) (q : UnitAddCircle × ℂ) :
    fibredPolySkew p α q = (circleRotation α q.1, (p q.1).eval q.2) := rfl

/-- Continuity of `PaperLib.Dynamics.fibredPolySkew` for a continuous fibered polynomial. -/
theorem continuous_fibredPolySkew {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    (α : ℝ) : Continuous (fibredPolySkew p α) :=
  ((isCircleDeg1MapLift_circleRotation α).toIsCircleMapLift.continuous_circleMap.comp
    continuous_fst).prodMk hp.continuous_eval

end CoveringsAndPolynomials

/-! ### Simple closed curves, invariant curves, and multipliers -/

section InvariantCurves

/-- A simple closed curve in $\mathbb{C}$ is a continuous injective map
$\gamma : \mathbb{T}^1 \to \mathbb{C}$. -/
@[expose]
def IsSimpleClosedCurve (γ : UnitAddCircle → ℂ) : Prop :=
  Continuous γ ∧ Function.Injective γ

/-- Characterization of `PaperLib.Dynamics.IsSimpleClosedCurve`. -/
@[grind =]
lemma isSimpleClosedCurve_iff {γ : UnitAddCircle → ℂ} :
    IsSimpleClosedCurve γ ↔ Continuous γ ∧ Function.Injective γ := Iff.rfl

/-- Continuity of a simple closed curve. -/
theorem IsSimpleClosedCurve.continuous {γ : UnitAddCircle → ℂ} (hγ : IsSimpleClosedCurve γ) :
    Continuous γ := hγ.1

/-- Injectivity of a simple closed curve. -/
theorem IsSimpleClosedCurve.injective {γ : UnitAddCircle → ℂ} (hγ : IsSimpleClosedCurve γ) :
    Function.Injective γ := hγ.2

/-- A simple closed curve is a closed embedding $\mathbb{T}^1 \hookrightarrow \mathbb{C}$. -/
theorem IsSimpleClosedCurve.isClosedEmbedding {γ : UnitAddCircle → ℂ}
    (hγ : IsSimpleClosedCurve γ) : Topology.IsClosedEmbedding γ :=
  hγ.1.isClosedEmbedding hγ.2

/-- Compactness of the image of a simple closed curve. -/
theorem IsSimpleClosedCurve.isCompact_range {γ : UnitAddCircle → ℂ}
    (hγ : IsSimpleClosedCurve γ) : IsCompact (Set.range γ) :=
  _root_.isCompact_range hγ.1

/-- A continuous curve $\gamma : \mathbb{T}^1 \to \mathbb{C}$ is an invariant curve for a
fibered map $(\theta, z) \mapsto (\theta + \alpha, f(\theta, z))$ if
$f(\theta, \gamma(\theta)) = \gamma(\theta + \alpha)$ for all $\theta \in \mathbb{T}^1$. -/
@[expose]
def IsInvariantFibredSection (f : UnitAddCircle → ℂ → ℂ) (α : ℝ) (γ : UnitAddCircle → ℂ) :
    Prop :=
  Continuous γ ∧ ∀ θ : UnitAddCircle, f θ (γ θ) = γ (circleRotation α θ)

/-- Characterization of `PaperLib.Dynamics.IsInvariantFibredSection`. -/
@[grind =]
lemma isInvariantFibredSection_iff {f : UnitAddCircle → ℂ → ℂ} {α : ℝ}
    {γ : UnitAddCircle → ℂ} :
    IsInvariantFibredSection f α γ ↔
      Continuous γ ∧ ∀ θ : UnitAddCircle, f θ (γ θ) = γ (circleRotation α θ) :=
  Iff.rfl

/-- A continuous curve $\gamma : \mathbb{T}^1 \to \mathbb{C}$ is an invariant curve for a
fibered polynomial $p_\theta$ over rotation by $\alpha$ if
$p_\theta(\gamma(\theta)) = \gamma(\theta + \alpha)$ for all $\theta \in \mathbb{T}^1$. -/
@[expose]
def IsInvariantCurve (p : UnitAddCircle → ℂ[X]) (α : ℝ) (γ : UnitAddCircle → ℂ) : Prop :=
  Continuous γ ∧ ∀ θ : UnitAddCircle, (p θ).eval (γ θ) = γ (circleRotation α θ)

/-- Characterization of `PaperLib.Dynamics.IsInvariantCurve`. -/
@[grind =]
lemma isInvariantCurve_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ} {γ : UnitAddCircle → ℂ} :
    IsInvariantCurve p α γ ↔
      Continuous γ ∧ ∀ θ : UnitAddCircle, (p θ).eval (γ θ) = γ (circleRotation α θ) :=
  Iff.rfl

/-- Bridge between `PaperLib.Dynamics.IsInvariantCurve` and
`PaperLib.Dynamics.IsInvariantFibredSection`. -/
theorem isInvariantCurve_iff_isInvariantFibredSection {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {γ : UnitAddCircle → ℂ} :
    IsInvariantCurve p α γ ↔ IsInvariantFibredSection (fun θ z ↦ (p θ).eval z) α γ :=
  Iff.rfl

/-- Haar-a.e. nonvanishing of $p_\theta'(u(\theta))$ and integrability of
$\theta \mapsto \log \|p_\theta'(u(\theta))\|$ with respect to normalized Haar measure on
`UnitAddCircle`. -/
@[expose]
def HasIntegrableCurveMultiplier (p : UnitAddCircle → ℂ[X]) (u : UnitAddCircle → ℂ) : Prop :=
  (∀ᵐ θ ∂AddCircle.haarAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) ∧
    MeasureTheory.Integrable
      (fun θ : UnitAddCircle ↦ Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖)
      AddCircle.haarAddCircle

/-- Characterization of `PaperLib.Dynamics.HasIntegrableCurveMultiplier`. -/
@[grind =]
lemma hasIntegrableCurveMultiplier_iff {p : UnitAddCircle → ℂ[X]} {u : UnitAddCircle → ℂ} :
    HasIntegrableCurveMultiplier p u ↔
      (∀ᵐ θ ∂AddCircle.haarAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) ∧
        MeasureTheory.Integrable
          (fun θ : UnitAddCircle ↦ Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖)
          AddCircle.haarAddCircle := Iff.rfl

/-- Haar-a.e. nonvanishing of the fiber derivative from `HasIntegrableCurveMultiplier`. -/
theorem HasIntegrableCurveMultiplier.ae_ne_zero {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ} (h : HasIntegrableCurveMultiplier p u) :
    ∀ᵐ θ ∂AddCircle.haarAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0 :=
  h.1

/-- Haar integrability of the log-derivative from `HasIntegrableCurveMultiplier`. -/
theorem HasIntegrableCurveMultiplier.integrable {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ} (h : HasIntegrableCurveMultiplier p u) :
    MeasureTheory.Integrable
      (fun θ : UnitAddCircle ↦ Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖)
      AddCircle.haarAddCircle :=
  h.2

/-- Nonvanishing continuous fiber derivative guarantees `HasIntegrableCurveMultiplier`. -/
theorem IsContinuousFibredPoly.hasIntegrableCurveMultiplier_of_ne_zero
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p) {u : UnitAddCircle → ℂ}
    (hu : Continuous u) (hne : ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) :
    HasIntegrableCurveMultiplier p u := by
  have hcont : Continuous fun θ : UnitAddCircle ↦
      Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖ :=
    (hp.continuous_derivative_eval.comp (continuous_id.prodMk hu)).norm.log
      fun θ ↦ norm_ne_zero_iff.mpr (hne θ)
  exact ⟨Filter.Eventually.of_forall hne,
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

/-- Fibered multiplier
$\kappa(u) = \exp\bigl(\int_{\mathbb{T}^1} \log \|p_\theta'(u(\theta))\|\, d\theta\bigr)$
when $p_\theta'(u(\theta)) \ne 0$ for Haar-a.e.\ $\theta \in \mathbb{T}^1$ and
$\theta \mapsto \log \|p_\theta'(u(\theta))\|$ is Haar-integrable on $\mathbb{T}^1$, and $0$
otherwise. -/
noncomputable def curveMultiplier (p : UnitAddCircle → ℂ[X]) (u : UnitAddCircle → ℂ) : ℝ := by
  classical
  exact if HasIntegrableCurveMultiplier p u then
    Real.exp
      (∫ θ : UnitAddCircle, Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖
        ∂AddCircle.haarAddCircle)
  else 0

/-- Nonnegativity of `PaperLib.Dynamics.curveMultiplier`. -/
theorem curveMultiplier_nonneg (p : UnitAddCircle → ℂ[X]) (u : UnitAddCircle → ℂ) :
    0 ≤ curveMultiplier p u := by
  classical
  dsimp only [curveMultiplier]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- When `HasIntegrableCurveMultiplier p u` fails (either $p_\theta'(u(\theta))$ vanishes on a set
of positive Haar measure or $\theta \mapsto \log \|p_\theta'(u(\theta))\|$ is not
Haar-integrable), `curveMultiplier p u = 0`. -/
theorem curveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ} (h : ¬ HasIntegrableCurveMultiplier p u) :
    curveMultiplier p u = 0 := by
  classical
  dsimp only [curveMultiplier]
  exact ite_eq_right_iff.mpr fun hint ↦ absurd hint h

/-- When $p_\theta'(u(\theta))$ fails to be Haar-a.e.\ nonzero on $\mathbb{T}^1$,
`curveMultiplier p u = 0`. -/
theorem curveMultiplier_eq_zero_of_not_ae_deriv_ne_zero {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ}
    (h : ¬ ∀ᵐ θ ∂AddCircle.haarAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) :
    curveMultiplier p u = 0 :=
  curveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier fun hint ↦ h hint.ae_ne_zero

/-- In the super-attracting case where $p_\theta'(u(\theta)) = 0$ for all $\theta$,
`curveMultiplier p u = 0`. -/
theorem curveMultiplier_eq_zero_of_forall_deriv_eq_zero {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ}
    (h0 : ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) = 0) :
    curveMultiplier p u = 0 := by
  refine curveMultiplier_eq_zero_of_not_ae_deriv_ne_zero fun hae ↦ ?_
  obtain ⟨θ, hθ⟩ := hae.exists
  exact hθ (h0 θ)

/-- When `HasIntegrableCurveMultiplier p u` holds, `curveMultiplier p u` equals
$\exp\bigl(\int_{\mathbb{T}^1} \log \|p_\theta'(u(\theta))\|\, d\theta\bigr)$. -/
theorem curveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ} (h : HasIntegrableCurveMultiplier p u) :
    curveMultiplier p u =
      Real.exp (∫ θ : UnitAddCircle, Real.log ‖(Polynomial.derivative (p θ)).eval (u θ)‖
        ∂AddCircle.haarAddCircle) := by
  classical
  dsimp only [curveMultiplier]
  exact ite_eq_left_iff.mpr fun hint ↦ absurd h hint

/-- Strict positivity of `curveMultiplier p u` when `HasIntegrableCurveMultiplier p u` holds. -/
theorem curveMultiplier_pos_of_hasIntegrableCurveMultiplier {p : UnitAddCircle → ℂ[X]}
    {u : UnitAddCircle → ℂ} (h : HasIntegrableCurveMultiplier p u) :
    0 < curveMultiplier p u := by
  rw [curveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier h]
  exact Real.exp_pos _

/-- An invariant curve $u$ is *attracting* if its multiplier satisfies $\kappa(u) < 1$
(with $\theta \mapsto \log\|p_\theta'(u(\theta))\|$ integrable when not super-attracting). -/
@[expose]
def IsAttractingInvariantCurve (p : UnitAddCircle → ℂ[X]) (α : ℝ) (u : UnitAddCircle → ℂ) :
    Prop :=
  IsInvariantCurve p α u ∧
    ((∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) = 0) ∨
      HasIntegrableCurveMultiplier p u) ∧
    curveMultiplier p u < 1

/-- Characterization of `PaperLib.Dynamics.IsAttractingInvariantCurve`. -/
@[grind =]
lemma isAttractingInvariantCurve_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {u : UnitAddCircle → ℂ} :
    IsAttractingInvariantCurve p α u ↔
      IsInvariantCurve p α u ∧
        ((∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) = 0) ∨
          HasIntegrableCurveMultiplier p u) ∧
        curveMultiplier p u < 1 := Iff.rfl

/-- An invariant curve $u$ is *repelling* if $\log\|p_\theta'(u(\theta))\| \in L^1(\mathbb{T}^1)$
and $1 < \kappa(u)$. -/
@[expose]
def IsRepellingInvariantCurve (p : UnitAddCircle → ℂ[X]) (α : ℝ) (u : UnitAddCircle → ℂ) :
    Prop :=
  IsInvariantCurve p α u ∧ HasIntegrableCurveMultiplier p u ∧ 1 < curveMultiplier p u

/-- Characterization of `PaperLib.Dynamics.IsRepellingInvariantCurve`. -/
@[grind =]
lemma isRepellingInvariantCurve_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {u : UnitAddCircle → ℂ} :
    IsRepellingInvariantCurve p α u ↔
      IsInvariantCurve p α u ∧ HasIntegrableCurveMultiplier p u ∧ 1 < curveMultiplier p u :=
  Iff.rfl

/-- An invariant curve $u$ is *indifferent* if $\log\|p_\theta'(u(\theta))\| \in L^1(\mathbb{T}^1)$
and $\kappa(u) = 1$. -/
@[expose]
def IsIndifferentInvariantCurve (p : UnitAddCircle → ℂ[X]) (α : ℝ) (u : UnitAddCircle → ℂ) :
    Prop :=
  IsInvariantCurve p α u ∧ HasIntegrableCurveMultiplier p u ∧ curveMultiplier p u = 1

/-- Characterization of `PaperLib.Dynamics.IsIndifferentInvariantCurve`. -/
@[grind =]
lemma isIndifferentInvariantCurve_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {u : UnitAddCircle → ℂ} :
    IsIndifferentInvariantCurve p α u ↔
      IsInvariantCurve p α u ∧ HasIntegrableCurveMultiplier p u ∧ curveMultiplier p u = 1 :=
  Iff.rfl

/-- An invariant curve $u$ is *super-attracting* if $p_\theta'(u(\theta)) = 0$ for all $\theta$. -/
@[expose]
def IsSuperAttractingInvariantCurve (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (u : UnitAddCircle → ℂ) : Prop :=
  IsInvariantCurve p α u ∧ ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) = 0

/-- Characterization of `PaperLib.Dynamics.IsSuperAttractingInvariantCurve`. -/
@[grind =]
lemma isSuperAttractingInvariantCurve_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {u : UnitAddCircle → ℂ} :
    IsSuperAttractingInvariantCurve p α u ↔
      IsInvariantCurve p α u ∧
        ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) = 0 := Iff.rfl

end InvariantCurves

/-! ### Multi-curves, unfoldings, lifts, and Lagrange interpolation -/

section MultiCurves

/-- Parametrization $\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ of an $n$-curve
induced by $\tilde{\gamma} : \mathbb{T}^1 \to \mathbb{C}$. -/
@[expose]
def multiCurveMap (n : ℕ) (γt : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    UnitAddCircle × ℂ :=
  (circleCovering n θ, γt θ)

/-- Evaluation of `PaperLib.Dynamics.multiCurveMap`. -/
@[grind =]
lemma multiCurveMap_apply (n : ℕ) (γt : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    multiCurveMap n γt θ = (circleCovering n θ, γt θ) := rfl

/-- Continuity of `PaperLib.Dynamics.multiCurveMap`. -/
theorem continuous_multiCurveMap {n : ℕ} {γt : UnitAddCircle → ℂ} (hγt : Continuous γt) :
    Continuous (multiCurveMap n γt) :=
  (continuous_circleCovering n).prodMk hγt

/-- Injectivity of `PaperLib.Dynamics.multiCurveMap` whenever $\tilde{\gamma}$ is injective. -/
theorem injective_multiCurveMap (n : ℕ) {γt : UnitAddCircle → ℂ}
    (hinj : Function.Injective γt) : Function.Injective (multiCurveMap n γt) :=
  fun _ _ h ↦ hinj (congr_arg Prod.snd h)

/-- Image $\Gamma = \gamma(\mathbb{T}^1) \subseteq \mathbb{T}^1 \times \mathbb{C}$ of an
$n$-curve. -/
@[expose]
def multiCurveSet (n : ℕ) (γt : UnitAddCircle → ℂ) : Set (UnitAddCircle × ℂ) :=
  Set.range (multiCurveMap n γt)

/-- Membership characterization for `PaperLib.Dynamics.multiCurveSet`. -/
@[grind =]
lemma mem_multiCurveSet_iff {n : ℕ} {γt : UnitAddCircle → ℂ} {q : UnitAddCircle × ℂ} :
    q ∈ multiCurveSet n γt ↔ ∃ θ : UnitAddCircle, circleCovering n θ = q.1 ∧ γt θ = q.2 := by
  simp [multiCurveSet, multiCurveMap_apply, Prod.ext_iff]

/-- A subset $\Gamma \subseteq \mathbb{T}^1 \times \mathbb{C}$ is an *$n$-curve* ($n \ge 1$) if it
is the image of $\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ for some continuous
unfolding $\tilde{\gamma} : \mathbb{T}^1 \to \mathbb{C}$ such that
$\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ is injective on $\mathbb{T}^1$ (an
embedded simple closed curve in $\mathbb{T}^1 \times \mathbb{C}$ with pairwise distinct fiber
values $\tilde{\gamma}(\theta + k/n)$). -/
@[expose]
def IsMultiCurve (n : ℕ) (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ γt : UnitAddCircle → ℂ,
    Continuous γt ∧ Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt

/-- Characterization of `PaperLib.Dynamics.IsMultiCurve`. -/
@[grind =]
lemma isMultiCurve_iff {n : ℕ} {Γ : Set (UnitAddCircle × ℂ)} :
    IsMultiCurve n Γ ↔
      1 ≤ n ∧ ∃ γt : UnitAddCircle → ℂ,
        Continuous γt ∧ Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt :=
  Iff.rfl

/-- A subset $\Gamma \subseteq \mathbb{T}^1 \times \mathbb{C}$ is a *$(p, n)$-curve* ($p, n \ge 1$)
if it is the disjoint union of $p$ components, each of which is an $n$-curve. -/
@[expose]
def IsPNMultiCurve (p n : ℕ) (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ p ∧ 1 ≤ n ∧ ∃ comp : Fin p → Set (UnitAddCircle × ℂ),
    Pairwise (Disjoint on comp) ∧ (∀ j : Fin p, IsMultiCurve n (comp j)) ∧ Γ = ⋃ j : Fin p, comp j

/-- Characterization of `PaperLib.Dynamics.IsPNMultiCurve`. -/
@[grind =]
lemma isPNMultiCurve_iff {p n : ℕ} {Γ : Set (UnitAddCircle × ℂ)} :
    IsPNMultiCurve p n Γ ↔
      1 ≤ p ∧ 1 ≤ n ∧ ∃ comp : Fin p → Set (UnitAddCircle × ℂ),
        Pairwise (Disjoint on comp) ∧ (∀ j : Fin p, IsMultiCurve n (comp j)) ∧
          Γ = ⋃ j : Fin p, comp j := Iff.rfl

/-- Unfolding curve $\theta \mapsto (\theta, \tilde{\gamma}(\theta))$ in
$\mathbb{T}^1 \times \mathbb{C}$. -/
@[expose]
def unfoldingCurve (γt : UnitAddCircle → ℂ) (θ : UnitAddCircle) : UnitAddCircle × ℂ :=
  (θ, γt θ)

/-- Evaluation of `PaperLib.Dynamics.unfoldingCurve`. -/
@[grind =]
lemma unfoldingCurve_apply (γt : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    unfoldingCurve γt θ = (θ, γt θ) := rfl

/-- Composing `unfoldingCurve γt` with `fibredCovering n` recovers `multiCurveMap n γt`. -/
@[simp, grind =]
theorem fibredCovering_comp_unfoldingCurve (n : ℕ) (γt : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    fibredCovering n (unfoldingCurve γt θ) = multiCurveMap n γt θ := rfl

/-- The $i$-th branch segment $\gamma_i(t) = \gamma((i + t)/n)$ ($i \in \mathrm{Fin}\,n$,
$t \in [0, 1]$) of an $n$-curve. -/
@[expose]
noncomputable def multiCurveBranch (n : ℕ) (γt : UnitAddCircle → ℂ) (i : Fin n) (t : ℝ) :
    UnitAddCircle × ℂ :=
  multiCurveMap n γt (((((i : ℕ) : ℝ) + t) / (n : ℝ) : ℝ) : UnitAddCircle)

/-- Evaluation of `PaperLib.Dynamics.multiCurveBranch`. -/
@[grind =]
lemma multiCurveBranch_apply (n : ℕ) (γt : UnitAddCircle → ℂ) (i : Fin n) (t : ℝ) :
    multiCurveBranch n γt i t =
      multiCurveMap n γt (((((i : ℕ) : ℝ) + t) / (n : ℝ) : ℝ) : UnitAddCircle) := rfl

/-- Concatenation continuity: $\gamma_i(1) = \gamma_{i+1}(0)$ for $i + 1 < n$. -/
theorem multiCurveBranch_one_eq_succ_zero {n : ℕ} (γt : UnitAddCircle → ℂ)
    {i : ℕ} (hi : i + 1 < n) :
    multiCurveBranch n γt ⟨i, by omega⟩ 1 = multiCurveBranch n γt ⟨i + 1, hi⟩ 0 := by
  simp only [multiCurveBranch_apply, Nat.cast_add, Nat.cast_one, add_zero]

/-- Periodic closure of the concatenated branch chain: $\gamma_{n-1}(1) = \gamma_0(0)$. -/
theorem multiCurveBranch_last_one_eq_first_zero {n : ℕ} (hn : 1 ≤ n) (γt : UnitAddCircle → ℂ) :
    multiCurveBranch n γt ⟨n - 1, by omega⟩ 1 = multiCurveBranch n γt ⟨0, by omega⟩ 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) / (n : ℝ) = (1 : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn0]
    ring
  simp only [multiCurveBranch_apply, hcast, Nat.cast_zero, zero_add, zero_div]
  rw [show ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp]

private lemma circleCovering_add_div_eq {n : ℕ} (hn : 1 ≤ n) (θ₀ : UnitAddCircle) (k : Fin n) :
    circleCovering n (θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) = circleCovering n θ₀ := by
  have hmem : θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) ∈
      Set.range (fun j : Fin n ↦ θ₀ + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := ⟨k, rfl⟩
  rw [← preimage_circleCovering_eq_range hn θ₀] at hmem
  exact hmem

private lemma fin_eq_of_gamma_add_div_eq {n : ℕ} (hn : 1 ≤ n) {γt : UnitAddCircle → ℂ}
    (hinj : Function.Injective (multiCurveMap n γt)) (θ₀ : UnitAddCircle) {k₁ k₂ : Fin n}
    (h : γt (θ₀ + (((k₁ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) =
      γt (θ₀ + (((k₂ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))) : k₁ = k₂ := by
  have hmap : multiCurveMap n γt (θ₀ + (((k₁ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) =
      multiCurveMap n γt (θ₀ + (((k₂ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := by
    simp only [multiCurveMap_apply, circleCovering_add_div_eq hn, h]
  have harg := add_left_cancel (hinj hmap)
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
    (((k₁ : ℕ) : ℝ) / (n : ℝ)) (((k₂ : ℕ) : ℝ) / (n : ℝ))).mp harg
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) = (n : ℤ) * m := by
    field_simp [hn0] at hm
    have hm' : ((k₁ : ℤ) : ℝ) - ((k₂ : ℤ) : ℝ) = ((n : ℤ) : ℝ) * (m : ℝ) := by
      simpa [sub_eq_add_neg, mul_comm] using hm
    exact_mod_cast hm'
  exact fin_sub_eq_mul_imp hsub

/-- Every fiber $\Gamma_\theta = \{z \in \mathbb{C} \mid (\theta, z) \in \Gamma\}$ of an $n$-curve
has cardinality $n$. -/
theorem ncard_fiber_multiCurveSet_eq {n : ℕ} (hn : 1 ≤ n) {γt : UnitAddCircle → ℂ}
    (hinj : Function.Injective (multiCurveMap n γt)) (θ : UnitAddCircle) :
    Set.ncard {z : ℂ | (θ, z) ∈ multiCurveSet n γt} = n := by
  obtain ⟨θ₀, rfl⟩ := surjective_circleCovering hn θ
  let f : Fin n → ℂ := fun k ↦ γt (θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))
  have hf_inj : Function.Injective f := fun _ _ hk ↦ fin_eq_of_gamma_add_div_eq hn hinj θ₀ hk
  have hset : {z : ℂ | (circleCovering n θ₀, z) ∈ multiCurveSet n γt} = Set.range f := by
    ext z
    simp only [mem_ofPred_eq, mem_multiCurveSet_iff, mem_range, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hmem : t ∈ circleCovering n ⁻¹' {circleCovering n θ₀} := by simpa using ht
      rw [preimage_circleCovering_eq_range hn θ₀] at hmem
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle), circleCovering_add_div_eq hn θ₀ k, rfl⟩
  rw [hset, Set.ncard_range_of_injective hf_inj]
  simp

/-- Uniqueness of the continuous unfolding lift of an $n$-curve once the base fiber point over $0$
is fixed. -/
theorem existsUnique_unfolding_of_basePt {n : ℕ} (hn : 1 ≤ n)
    {γt₁ γt₂ : UnitAddCircle → ℂ} (h1c : Continuous γt₁) (h2c : Continuous γt₂)
    (h2inj : Function.Injective (multiCurveMap n γt₂))
    (hset : multiCurveSet n γt₁ = multiCurveSet n γt₂) (hbase : γt₁ 0 = γt₂ 0) :
    γt₁ = γt₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let σ : ℝ → UnitAddCircle := fun x ↦ ((x / (n : ℝ) : ℝ) : UnitAddCircle)
  have hσ_cont : Continuous σ := by fun_prop
  have hmem : ∀ x : ℝ, (circleCovering n (σ x), γt₁ (σ x)) ∈ multiCurveSet n γt₂ := by
    intro x
    rw [← hset]
    exact ⟨σ x, rfl⟩
  have hex : ∀ x : ℝ, ∃ k : Fin n,
      γt₁ (σ x) = γt₂ (σ x + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := by
    intro x
    obtain ⟨t, ht1, ht2⟩ := mem_multiCurveSet_iff.mp (hmem x)
    have hpre : t ∈ circleCovering n ⁻¹' {circleCovering n (σ x)} := by simpa using ht1
    rw [preimage_circleCovering_eq_range hn (σ x)] at hpre
    obtain ⟨k, rfl⟩ := hpre
    exact ⟨k, ht2.symm⟩
  let branch : Fin n → ℝ → ℂ := fun k x ↦
    γt₂ (σ x + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))
  have hbranch_cont : ∀ k : Fin n, Continuous (branch k) := fun k ↦
    h2c.comp (hσ_cont.add continuous_const)
  have hdisj : ∀ (k₁ k₂ : Fin n) (x : ℝ), k₁ ≠ k₂ → branch k₁ x ≠ branch k₂ x := by
    intro k₁ k₂ x hne heq
    exact hne (fin_eq_of_gamma_add_div_eq hn h2inj (σ x) heq)
  let k₀ : Fin n := ⟨0, by omega⟩
  have hk₀_zero : γt₁ (σ 0) = branch k₀ 0 := by
    simp [σ, branch, k₀, hbase]
  have hclopen : IsClopen {x : ℝ | γt₁ (σ x) = branch k₀ x} := by
    refine ⟨isClosed_eq (h1c.comp hσ_cont) (hbranch_cont k₀), ?_⟩
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hne_other : ∀ k : Fin n, k ≠ k₀ → γt₁ (σ x) ≠ branch k x := by
      intro k hkne heq
      rw [hx] at heq
      exact hdisj k₀ k x hkne.symm heq
    have hopen_k : ∀ k : Fin n, k ≠ k₀ → IsOpen {y : ℝ | γt₁ (σ y) ≠ branch k y} := fun k _ ↦
      isClosed_diagonal.isOpen_compl.preimage ((h1c.comp hσ_cont).prodMk (hbranch_cont k))
    let S : Set ℝ := ⋂ k : {k : Fin n // k ≠ k₀}, {y : ℝ | γt₁ (σ y) ≠ branch k.1 y}
    refine ⟨S, fun y hy ↦ ?_, isOpen_iInter_of_finite fun k ↦ hopen_k k.1 k.2, ?_⟩
    · obtain ⟨k, hk⟩ := hex y
      by_cases hkk₀ : k = k₀
      · exact hkk₀ ▸ hk
      · exact absurd hk ((Set.mem_iInter.mp hy ⟨k, hkk₀⟩))
    · exact Set.mem_iInter.mpr fun k ↦ hne_other k.1 k.2
  have huniv : {x : ℝ | γt₁ (σ x) = branch k₀ x} = Set.univ :=
    hclopen.eq_univ ⟨0, hk₀_zero⟩
  ext θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hxt := Set.eq_univ_iff_forall.mp huniv ((n : ℝ) * t)
  simp only [mem_ofPred_eq, σ, branch, k₀, Nat.cast_zero, zero_div,
    AddCircle.coe_zero, add_zero] at hxt
  rwa [mul_div_cancel_left₀ _ hn0] at hxt

/-- Lifted rotation step $(\alpha + \tau) / n \in \mathbb{T}^1$ for jumping index
$\tau \in \mathrm{Fin}\,n$. -/
@[expose]
noncomputable def liftedStepAngle (n : ℕ) (α : ℝ) (τ : Fin n) : UnitAddCircle :=
  (((α + ((τ : ℕ) : ℝ)) / (n : ℝ) : ℝ) : UnitAddCircle)

/-- Multiplying `liftedStepAngle n α τ` by `n` recovers `circleRotation α 0` (`1 ≤ n`). -/
lemma circleCovering_liftedStepAngle {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (τ : Fin n) :
    circleCovering n (liftedStepAngle n α τ) = ((α : ℝ) : UnitAddCircle) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [liftedStepAngle]
  rw [circleCovering_coe, mul_div_cancel₀ _ hn0, coe_add_nat]

/-- Simp-normal form for `circleCovering_liftedStepAngle`. -/
@[simp]
lemma nsmul_liftedStepAngle {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (τ : Fin n) :
    n • liftedStepAngle n α τ = ((α : ℝ) : UnitAddCircle) := by
  rw [← circleCovering_apply, circleCovering_liftedStepAngle hn]

/-- Lifted skew-product map $\widetilde{F}_\tau(\theta, z) =
\bigl(\theta + \frac{\alpha + \tau}{n}, f(n \cdot \theta, z)\bigr)$ on `UnitAddCircle × ℂ`. -/
@[expose]
noncomputable def liftedFibredSkew (n : ℕ) (f : UnitAddCircle → ℂ → ℂ) (α : ℝ) (τ : Fin n)
    (q : UnitAddCircle × ℂ) : UnitAddCircle × ℂ :=
  (q.1 + liftedStepAngle n α τ, f (circleCovering n q.1) q.2)

/-- Evaluation of `PaperLib.Dynamics.liftedFibredSkew`. -/
@[grind =]
lemma liftedFibredSkew_apply (n : ℕ) (f : UnitAddCircle → ℂ → ℂ) (α : ℝ) (τ : Fin n)
    (q : UnitAddCircle × ℂ) :
    liftedFibredSkew n f α τ q = (q.1 + liftedStepAngle n α τ, f (circleCovering n q.1) q.2) :=
  rfl

/-- Commutative diagram $\Pi_n \circ \widetilde{F}_\tau = F \circ \Pi_n$ for every
$\tau \in \mathrm{Fin}\,n$ (`1 ≤ n`). -/
theorem fibredCovering_comp_liftedFibredSkew {n : ℕ} (hn : 1 ≤ n)
    (f : UnitAddCircle → ℂ → ℂ) (α : ℝ) (τ : Fin n) (q : UnitAddCircle × ℂ) :
    fibredCovering n (liftedFibredSkew n f α τ q) =
      (circleRotation α (fibredCovering n q).1,
        f (fibredCovering n q).1 (fibredCovering n q).2) := by
  ext
  · simp only [fibredCovering_apply, liftedFibredSkew_apply, circleCovering_apply, nsmul_add]
    rw [← circleCovering_apply n (liftedStepAngle n α τ), circleCovering_liftedStepAngle hn]
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (n • q.1)
    rw [← ht, circleRotation_coe, ← AddCircle.coe_add, add_comm t α]
  · rfl

/-- A subset $\Gamma \subseteq \mathbb{T}^1 \times \mathbb{C}$ is a *dynamically invariant
$n$-curve* for $(\theta, z) \mapsto (\theta + \alpha, f(\theta, z))$ if $1 \le n$ and $\Gamma$ is
induced by a continuous unfolding $\tilde{\gamma} : \mathbb{T}^1 \to \mathbb{C}$ such that
$\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ is injective on $\mathbb{T}^1$ and
$\tilde{\gamma}$ is invariant under some deck-shifted lift $\widetilde{F}_\tau$
($\tau \in \mathrm{Fin}\,n$). -/
@[expose]
def IsInvariantMultiCurve (n : ℕ) (f : UnitAddCircle → ℂ → ℂ) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
    Continuous γt ∧ Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
      ∀ θ : UnitAddCircle, f (circleCovering n θ) (γt θ) = γt (θ + liftedStepAngle n α τ)

/-- Characterization of `PaperLib.Dynamics.IsInvariantMultiCurve`. -/
@[grind =]
lemma isInvariantMultiCurve_iff {n : ℕ} {f : UnitAddCircle → ℂ → ℂ} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} :
    IsInvariantMultiCurve n f α Γ ↔
      1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
        Continuous γt ∧ Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
          ∀ θ : UnitAddCircle, f (circleCovering n θ) (γt θ) = γt (θ + liftedStepAngle n α τ) :=
  Iff.rfl

/-- Branch-jumping equivalence: the lifted invariance equation
$f(n \cdot \theta, \tilde{\gamma}(\theta)) = \tilde{\gamma}(\theta + (\alpha + \tau)/n)$
is equivalent to the branch jumping relation
$f(\theta, \gamma_i(t)_2) = \gamma_{i + \tau \bmod n}(t + \alpha)_2$ along the concatenated
branches. -/
theorem lifted_invariance_iff_branch_jump {n : ℕ} (hn : 1 ≤ n)
    (f : UnitAddCircle → ℂ → ℂ) (α : ℝ) (γt : UnitAddCircle → ℂ) (τ : Fin n) :
    (∀ θ : UnitAddCircle, f (circleCovering n θ) (γt θ) = γt (θ + liftedStepAngle n α τ)) ↔
      ∀ (i : Fin n) (t : ℝ),
        f (t : UnitAddCircle) (multiCurveBranch n γt i t).2 =
          (multiCurveBranch n γt ⟨(i.1 + τ.1) % n, Nat.mod_lt _ (by omega)⟩ (t + α)).2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hinv i t
    obtain ⟨θ, hθ⟩ : ∃ θ : UnitAddCircle,
        θ = (((((i : ℕ) : ℝ) + t) / (n : ℝ) : ℝ) : UnitAddCircle) := ⟨_, rfl⟩
    have hcov : circleCovering n θ = (t : UnitAddCircle) := by
      rw [hθ, circleCovering_coe, mul_div_cancel₀ _ hn0, add_comm, coe_add_nat]
    have hstep : θ + liftedStepAngle n α τ =
        (((((i.1 + τ.1) % n : ℕ) : ℝ) + (t + α)) / (n : ℝ) : UnitAddCircle) := by
      rw [hθ]
      dsimp only [liftedStepAngle]
      rw [← AddCircle.coe_add]
      let q : ℕ := (i.1 + τ.1) / n
      have hdiv : i.1 + τ.1 = n * q + (i.1 + τ.1) % n := (Nat.div_add_mod (i.1 + τ.1) n).symm
      have hdivR : ((i : ℕ) : ℝ) + ((τ : ℕ) : ℝ) =
          (n : ℝ) * (q : ℝ) + (((i.1 + τ.1) % n : ℕ) : ℝ) := by exact_mod_cast hdiv
      have harg : (((i : ℕ) : ℝ) + t) / (n : ℝ) + (α + ((τ : ℕ) : ℝ)) / (n : ℝ) =
          ((((i.1 + τ.1) % n : ℕ) : ℝ) + (t + α)) / (n : ℝ) + (q : ℝ) := by
        field_simp [hn0]
        linarith
      rw [harg, coe_add_nat]
    simp only [multiCurveBranch_apply, multiCurveMap_apply, ← hθ, ← hstep]
    have h1 := hinv θ
    rwa [hcov] at h1
  · intro hjump θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have h0 := hjump ⟨0, by omega⟩ ((n : ℝ) * t)
    have harg0 : ((((0 : ℕ) : ℝ) + (n : ℝ) * t) / (n : ℝ) : ℝ) = t := by
      simp [hn0]
    have hstep : (t : UnitAddCircle) + liftedStepAngle n α τ =
        (((((0 + τ.1) % n : ℕ) : ℝ) + ((n : ℝ) * t + α)) / (n : ℝ) : UnitAddCircle) := by
      dsimp only [liftedStepAngle]
      rw [← AddCircle.coe_add, zero_add, Nat.mod_eq_of_lt τ.isLt]
      congr 1
      field_simp [hn0]
      ring
    simp only [multiCurveBranch_apply, multiCurveMap_apply, harg0, ← hstep,
      ← circleCovering_coe] at h0
    exact h0

end MultiCurves

/-! ### Lagrange interpolation fibered polynomials -/

section LagrangeInterpolation

private noncomputable def lagrangePreimagePoly (n : ℕ) (γt : UnitAddCircle → ℂ)
    (α : ℝ) (τ : Fin n) (t : UnitAddCircle) : ℂ[X] :=
  ∑ k : Fin n,
    Polynomial.C (γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ)) *
      ∏ j ∈ Finset.univ.erase k,
        Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
          γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
          (Polynomial.X - Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))

private lemma lagrangePreimagePoly_shift {n : ℕ} (hn : 1 ≤ n) (γt : UnitAddCircle → ℂ)
    (α : ℝ) (τ : Fin n) (t : UnitAddCircle) :
    lagrangePreimagePoly n γt α τ (t + ((1 : ℝ) / (n : ℝ) : UnitAddCircle)) =
      lagrangePreimagePoly n γt α τ t := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : Fin n ≃ Fin n :=
    { toFun := fun k ↦ ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun k ↦ ⟨(k.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.1 + 1 + (n - 1) = k.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.1 + (n - 1) + 1 = k.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
  have hshift : ∀ k : Fin n,
      (t + ((1 : ℝ) / (n : ℝ) : UnitAddCircle)) + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) =
        t + (((e k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) := fun k ↦ by
    change (t + ((1 : ℝ) / (n : ℝ) : UnitAddCircle)) + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) =
      t + ((((k.1 + 1) % n : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)
    by_cases hk : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hk, add_assoc, ← AddCircle.coe_add]
      congr 2
      push_cast
      ring
    · have hkn : k.1 + 1 = n := by omega
      rw [hkn, Nat.mod_self, Nat.cast_zero, zero_div, AddCircle.coe_zero, add_zero,
        add_assoc, ← AddCircle.coe_add]
      have h1 : (1 : ℝ) / (n : ℝ) + ((k : ℕ) : ℝ) / (n : ℝ) = 1 := by
        have hkR : ((k : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn0]
        linarith
      rw [h1]
      simp
  conv_rhs => rw [lagrangePreimagePoly, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · rw [hshift k]
  · simp_rw [hshift]
    have hmap : (Finset.univ.erase k).map e.toEmbedding = Finset.univ.erase (e k) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, haj⟩ ↦ haj ▸ e.injective.ne ha,
        fun hj ↦ ⟨e.symm j, fun h ↦ hj (by simpa using congr_arg e h), e.apply_symm_apply j⟩⟩
    rw [← hmap, Finset.prod_map]
    rfl

private lemma lagrangePreimagePoly_eq_of_circleCovering_eq {n : ℕ} (hn : 1 ≤ n)
    (γt : UnitAddCircle → ℂ) (α : ℝ) (τ : Fin n) {t₁ t₂ : UnitAddCircle}
    (ht : circleCovering n t₁ = circleCovering n t₂) :
    lagrangePreimagePoly n γt α τ t₁ = lagrangePreimagePoly n γt α τ t₂ := by
  have hmem : t₂ ∈ circleCovering n ⁻¹' {circleCovering n t₁} := by simpa using ht.symm
  rw [preimage_circleCovering_eq_range hn t₁] at hmem
  obtain ⟨k, rfl⟩ := hmem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    dsimp only
    have hk_eq : t₁ + (((k.succ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle) =
        (t₁ + (((k.castSucc : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle)) +
          ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle) := by
      rw [add_assoc, ← AddCircle.coe_add]
      congr 2
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hk_eq, lagrangePreimagePoly_shift hn]
    refine ih ?_
    have hlt : (k.castSucc : ℕ) < m + 1 := k.castSucc.isLt
    have hcoe :
        circleCovering (m + 1)
          (t₁ + (((k.castSucc : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle)) =
        circleCovering (m + 1) t₁ := by
      have hmem' :
          t₁ + (((k.castSucc : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle) ∈
            Set.range (fun j : Fin (m + 1) ↦
              t₁ + (((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) : UnitAddCircle)) :=
        ⟨⟨k.castSucc, hlt⟩, rfl⟩
      rw [← preimage_circleCovering_eq_range hn t₁] at hmem'
      exact hmem'
    exact hcoe.symm

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma continuous_coeff_finset_prod {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (P : ι → X → ℂ[X])
    (hP : ∀ i ∈ s, ∀ m : ℕ, Continuous fun x ↦ (P i x).coeff m) :
    ∀ m : ℕ, Continuous fun x ↦ (∏ i ∈ s, P i x).coeff m := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact continuous_const
  | @insert a s ha ih =>
    intro m
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact continuous_finset_sum (X := X) (M := ℂ) _ _ fun p _ ↦
      (hP a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) p.2)

/-- Degree-$(n - 1)$ Lagrange interpolation fibered polynomial sending each fiber point
$\gamma_i(\theta)$ of an $n$-curve to $\gamma_{i + \tau}(\theta + \alpha)$. -/
noncomputable def lagrangeFibredPoly (n : ℕ) (γt : UnitAddCircle → ℂ)
    (α : ℝ) (τ : Fin n) (θ : UnitAddCircle) : ℂ[X] :=
  if hn : 1 ≤ n then
    ∑ k : Fin n,
      Polynomial.C (γt (Function.surjInv (surjective_circleCovering hn) θ +
          (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ)) *
        ∏ j ∈ Finset.univ.erase k,
          Polynomial.C ((γt (Function.surjInv (surjective_circleCovering hn) θ +
              (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
            γt (Function.surjInv (surjective_circleCovering hn) θ +
              (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
            (Polynomial.X - Polynomial.C (γt (Function.surjInv (surjective_circleCovering hn) θ +
              (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))
  else 0

private lemma lagrangeFibredPoly_circleCovering {n : ℕ} (hn : 1 ≤ n) (γt : UnitAddCircle → ℂ)
    (α : ℝ) (τ : Fin n) (t : UnitAddCircle) :
    lagrangeFibredPoly n γt α τ (circleCovering n t) = lagrangePreimagePoly n γt α τ t := by
  change (if hn' : 1 ≤ n then
    lagrangePreimagePoly n γt α τ (Function.surjInv (surjective_circleCovering hn')
      (circleCovering n t)) else 0) = lagrangePreimagePoly n γt α τ t
  simp only [hn, ↓reduceDIte]
  exact lagrangePreimagePoly_eq_of_circleCovering_eq hn γt α τ
    (Function.surjInv_eq (surjective_circleCovering hn) (circleCovering n t))

/-- Degree bound $\deg(p_\theta) \le n - 1$ for `PaperLib.Dynamics.lagrangeFibredPoly` (`1 ≤ n`). -/
theorem natDegree_lagrangeFibredPoly_le {n : ℕ} (hn : 1 ≤ n) (γt : UnitAddCircle → ℂ)
    (α : ℝ) (τ : Fin n) (θ : UnitAddCircle) :
    (lagrangeFibredPoly n γt α τ θ).natDegree ≤ n - 1 := by
  obtain ⟨t, rfl⟩ := surjective_circleCovering hn θ
  rw [lagrangeFibredPoly_circleCovering hn]
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ : Finset (Fin n)) (n := n - 1)
    (fun k : Fin n ↦
      Polynomial.C (γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ)) *
        ∏ j ∈ Finset.univ.erase k,
          Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
            γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
            (Polynomial.X -
              Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))))
    fun k _ ↦ ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le (Finset.univ.erase k) _) ?_
  have hdeg : ∀ j ∈ Finset.univ.erase k,
      (Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
        γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
        (Polynomial.X -
          Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))).natDegree ≤ 1 :=
    fun j _ ↦ le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  calc
    ∑ j ∈ Finset.univ.erase k,
        (Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
          γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
          (Polynomial.X -
            Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase k, 1 :=
        Finset.sum_le_sum (f := fun j : Fin n ↦
          (Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
            γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
            (Polynomial.X -
              Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))).natDegree)
          fun j hj ↦ hdeg j hj
    _ = (Finset.univ.erase k).card := by simp
    _ = n - 1 := by simp [Finset.card_erase_of_mem]

/-- Continuity of `PaperLib.Dynamics.lagrangeFibredPoly` whenever $\tilde{\gamma}$ is continuous
and $\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ is injective on $\mathbb{T}^1$. -/
theorem isContinuousFibredPoly_lagrangeFibredPoly {n : ℕ} (hn : 1 ≤ n)
    {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (hinj : Function.Injective (multiCurveMap n γt)) (α : ℝ) (τ : Fin n) :
    IsContinuousFibredPoly (lagrangeFibredPoly n γt α τ) := by
  refine ⟨⟨n - 1, natDegree_lagrangeFibredPoly_le hn γt α τ⟩, fun m ↦ ?_⟩
  have hquot : Topology.IsQuotientMap (circleCovering n) :=
    (isOpenMap_circleCovering hn).isQuotientMap (continuous_circleCovering n)
      (surjective_circleCovering hn)
  rw [hquot.continuous_iff]
  have heq : ((fun θ ↦ (lagrangeFibredPoly n γt α τ θ).coeff m) ∘ circleCovering n) =
      fun t : UnitAddCircle ↦ (lagrangePreimagePoly n γt α τ t).coeff m := by
    ext t
    exact congr_arg (fun P : ℂ[X] ↦ P.coeff m) (lagrangeFibredPoly_circleCovering hn γt α τ t)
  rw [heq]
  have hcoeff_eq : ∀ t : UnitAddCircle, (lagrangePreimagePoly n γt α τ t).coeff m =
      ∑ k : Fin n,
        γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ) *
          (∏ j ∈ Finset.univ.erase k,
            Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
              γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
              (Polynomial.X -
                Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))).coeff m := by
    intro t
    rw [lagrangePreimagePoly, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Polynomial.coeff_C_mul _
  simp_rw [hcoeff_eq]
  refine continuous_finset_sum (X := UnitAddCircle) (M := ℂ)
    (Finset.univ : Finset (Fin n)) _ fun k _ ↦ ?_
  have hshift_k : Continuous fun t : UnitAddCircle ↦
      γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ) :=
    hγt.comp
      ((continuous_add_const (liftedStepAngle n α τ)).comp
        (continuous_add_const (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))
  refine hshift_k.mul ?_
  refine continuous_coeff_finset_prod (Finset.univ.erase k)
    (fun j t ↦
      Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
        γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
        (Polynomial.X -
          Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))))
    (fun j hj r ↦ ?_) m
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hsub_ne : ∀ t : UnitAddCircle,
      γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
        γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) ≠ 0 := by
    intro t h0
    exact hjk (fin_eq_of_gamma_add_div_eq hn hinj t (sub_eq_zero.mp h0).symm)
  have hk_cont : Continuous fun t : UnitAddCircle ↦
      γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) :=
    hγt.comp (continuous_add_const (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))
  have hj_cont : Continuous fun t : UnitAddCircle ↦
      γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) :=
    hγt.comp (continuous_add_const (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))
  have hinv_cont : Continuous fun t : UnitAddCircle ↦
      (γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
        γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹ :=
    (hk_cont.sub hj_cont).inv₀ hsub_ne
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases r with _ | _ | r
  · simp only [one_ne_zero, ↓reduceIte, zero_sub, mul_neg]
    exact continuous_neg.comp (hinv_cont.mul hj_cont)
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero, mul_one]
    exact hinv_cont
  · simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      and_self, sub_self, mul_zero]
    exact continuous_const (X := UnitAddCircle) (Y := ℂ)

/-- Evaluation of `lagrangeFibredPoly` at any lifted point $\tilde{\gamma}(t)$ gives
$\tilde{\gamma}(t + (\alpha + \tau)/n)$, so the induced $n$-curve is dynamically invariant with
jumping index $\tau$. -/
theorem eval_lagrangeFibredPoly_eq {n : ℕ} (hn : 1 ≤ n)
    {γt : UnitAddCircle → ℂ} (hinj : Function.Injective (multiCurveMap n γt))
    (α : ℝ) (τ : Fin n) (t : UnitAddCircle) :
    (lagrangeFibredPoly n γt α τ (circleCovering n t)).eval (γt t) =
      γt (t + liftedStepAngle n α τ) := by
  rw [lagrangeFibredPoly_circleCovering hn]
  dsimp only [lagrangePreimagePoly]
  rw [eval_finset_sum]
  let k₀ : Fin n := ⟨0, by omega⟩
  rw [Finset.sum_eq_single (M := ℂ)
    (f := fun k : Fin n ↦
      (Polynomial.C (γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) + liftedStepAngle n α τ)) *
        ∏ j ∈ Finset.univ.erase k,
          Polynomial.C ((γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
            γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹) *
            (Polynomial.X -
              Polynomial.C (γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))))).eval (γt t))
    k₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hk0_arg : t + (((k₀ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) = t := by
      simp [k₀]
    have hprod : ∏ j ∈ Finset.univ.erase k₀,
        (γt (t + (((k₀ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
          γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹ *
        (γt t - γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjk : j ≠ k₀ := (Finset.mem_erase.mp hj).1
      rw [hk0_arg]
      have hsub : γt t - γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) ≠ 0 := by
        intro h0
        apply hjk
        have heq : γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) =
            γt (t + (((k₀ : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := by
          rw [hk0_arg]
          exact (sub_eq_zero.mp h0).symm
        exact fin_eq_of_gamma_add_div_eq hn hinj t heq
      exact inv_mul_cancel₀ hsub
    rw [hk0_arg] at hprod ⊢
    rw [hprod, mul_one]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hk0_mem : k₀ ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
    have hzero : ∏ j ∈ Finset.univ.erase k,
        (γt (t + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) -
          γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))⁻¹ *
        (γt t - γt (t + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))) = 0 := by
      refine Finset.prod_eq_zero hk0_mem ?_
      simp [k₀]
    rw [hzero, mul_zero]

/-- The $n$-curve induced by $\tilde{\gamma}$ is a dynamically invariant $n$-curve for
`lagrangeFibredPoly n γt α τ` with jumping index $\tau$. -/
theorem isInvariantMultiCurve_lagrangeFibredPoly {n : ℕ} (hn : 1 ≤ n)
    {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (hinj : Function.Injective (multiCurveMap n γt)) (α : ℝ) (τ : Fin n) :
    IsInvariantMultiCurve n (fun θ z ↦ (lagrangeFibredPoly n γt α τ θ).eval z) α
      (multiCurveSet n γt) :=
  ⟨hn, γt, τ, hγt, hinj, rfl, eval_lagrangeFibredPoly_eq hn hinj α τ⟩

end LagrangeInterpolation

end PaperLib.Dynamics
