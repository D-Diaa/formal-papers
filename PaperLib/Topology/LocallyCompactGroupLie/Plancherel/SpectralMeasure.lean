module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.CenterSpectrum
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
public import TauCeti.Analysis.CStarAlgebra.CharacterSpaceMeasure
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Separable Central Spectrum, Spectral Measures, and Kaplansky Approximation

This module constructs the separable commutative C⋆-subalgebra `centerAlg μ D P d` of the center
$Z(\mathcal{L}(G))$, its compact metrizable (Polish) Gelfand spectrum `CenterSpec μ D P d`, the
disjoint-union Standard Borel total spectrum `TotalSpec μ D P`, the finite spectral measures
`specMeasure μ D P d` representing the cyclic corner functionals $\langle \zeta_d, a \zeta_d
\rangle$, the isometric spectral identification `specIso μ D P d : H_{d,0,0} →ₗᵢ L²(specMeasure)`,
and bounded strong-operator Kaplansky sequences in the countable group $*$-algebra
`groupStarAlg μ D P`.

## Main declarations

- `TopologicalGroup.Plancherel.opStarAlg`, `TopologicalGroup.Plancherel.groupStarAlg`,
  `TopologicalGroup.Plancherel.exists_kaplansky_seq`: countable generator $*$-algebras inside
  $\mathcal{L}(G)$ and strong-operator bounded Kaplansky approximation by `groupStarAlg`.
- `TopologicalGroup.Plancherel.centerAlg`, `TopologicalGroup.Plancherel.centerGenSeq`: separable
  unital commutative C⋆-subalgebra of $Z(\mathcal{L}(G))$ containing $z_d$, `P.cApprox d`, and all
  matrix coordinates of elements of `opStarAlg`.
- `TopologicalGroup.Plancherel.CenterSpec`, `TopologicalGroup.Plancherel.TotalSpec`: Polish and
  Standard Borel Gelfand spectra over the Type I central summands.
- `TopologicalGroup.Plancherel.specMeasure`, `TopologicalGroup.Plancherel.specIso`,
  `TopologicalGroup.Plancherel.ae_nonneg_of_forall_integral_norm_sq_mul_nonneg`: spectral measures
  on `CenterSpec`, isometric diagonalization of `cornerSpace`, and the positivity criterion on
  continuous functions.
-/

@[expose] public section

open Filter MeasureTheory Set Topology WeakDual
open scoped CompactlySupported ENNReal InnerProductSpace ComplexConjugate IsMulCommutative

namespace TopologicalGroup

namespace Plancherel

universe u

private lemma isClosed_vna_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  have heq : (M : Set (H →L[ℂ] H)) =
      ⋂ x ∈ (M.commutant : Set (H →L[ℂ] H)), {T : H →L[ℂ] H | x * T = T * x} := by
    ext T
    conv_lhs => rw [← M.commutant_commutant]
    rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma denseRange_ratComplex :
    DenseRange (fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hre : z.re ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast z.re
  have him : z.im ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast z.im
  rw [Metric.mem_closure_iff] at hre him
  obtain ⟨r₁, ⟨q₁, rfl⟩, hr₁⟩ := hre (ε / 2) (half_pos hε)
  obtain ⟨r₂, ⟨q₂, rfl⟩, hr₂⟩ := him (ε / 2) (half_pos hε)
  refine ⟨(q₁ : ℂ) + (q₂ : ℂ) * Complex.I, ⟨(q₁, q₂), rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : z - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
      ((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsub]
  calc ‖((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (q₁ : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |z.re - (q₁ : ℝ)| + |z.im - (q₂ : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = dist z.re (q₁ : ℝ) + dist z.im (q₂ : ℝ) := by rw [Real.dist_eq, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hr₁ hr₂
    _ = ε := add_halves ε

section OperatorAlgebras

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

/-- Countable index type for generators of the countable operator $*$-algebra: group translations
from `P.G0`, convolution operators `leftConvOp μ (P.A0 k)`, and their adjoints. -/
abbrev GenIdx : Type u := P.G0 ⊕ ℕ ⊕ ℕ

/-- Involution on generator indices corresponding to taking operator adjoints. -/
def genSwap : GenIdx μ D P → GenIdx μ D P
  | Sum.inl g => Sum.inl g⁻¹
  | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr k)
  | Sum.inr (Sum.inr k) => Sum.inr (Sum.inl k)

/-- Countable generator family in $\mathcal{L}(G)$ indexed by `GenIdx μ D P`. -/
noncomputable def genOp : GenIdx μ D P → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  | Sum.inl g => leftRegularRep μ g.1
  | Sum.inr (Sum.inl k) => leftConvOp μ (P.A0 k)
  | Sum.inr (Sum.inr k) => star (leftConvOp μ (P.A0 k))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsInvInvariant] in
private lemma star_leftRegularRep (g : G) :
    star (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = leftRegularRep μ g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [(isUnitary_leftRegularRep μ).inner_map_left g⁻¹ x y, inv_inv]

private lemma genOp_genSwap (a : GenIdx μ D P) :
    genOp μ D P (genSwap μ D P a) = star (genOp μ D P a) := by
  cases a with
  | inl g => exact (star_leftRegularRep μ g.1).symm
  | inr b =>
    cases b with
    | inl k => rfl
    | inr k => simp only [genSwap, genOp, star_star]

lemma genOp_mem_leftRegularVNA (a : GenIdx μ D P) :
    genOp μ D P a ∈ leftRegularVNA μ := by
  cases a with
  | inl g =>
    exact VonNeumannAlgebra.subset_adjoin
      (s := Set.range fun x : G ↦ (leftRegularRep μ x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⟨g.1, rfl⟩
  | inr b =>
    cases b with
    | inl k => exact leftConvOp_mem_leftRegularVNA μ (P.A0 k)
    | inr k => exact star_mem (leftConvOp_mem_leftRegularVNA μ (P.A0 k))

/-- Product of a finite list of generators from `genOp μ D P`. -/
noncomputable def wordOp (l : List (GenIdx μ D P)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (l.map (genOp μ D P)).prod

@[simp]
lemma wordOp_nil : wordOp μ D P [] = 1 := rfl

@[simp]
lemma wordOp_append (l₁ l₂ : List (GenIdx μ D P)) :
    wordOp μ D P (l₁ ++ l₂) = wordOp μ D P l₁ * wordOp μ D P l₂ := by
  simp only [wordOp, List.map_append, List.prod_append]

lemma wordOp_mem_leftRegularVNA (l : List (GenIdx μ D P)) :
    wordOp μ D P l ∈ leftRegularVNA μ := by
  induction l with
  | nil => exact one_mem _
  | cons a t ih =>
    simp only [wordOp, List.map_cons, List.prod_cons]
    exact mul_mem (genOp_mem_leftRegularVNA μ D P a) ih

lemma star_wordOp (l : List (GenIdx μ D P)) :
    star (wordOp μ D P l) = wordOp μ D P (l.reverse.map (genSwap μ D P)) := by
  induction l with
  | nil => simp [wordOp]
  | cons a t ih =>
    simp only [wordOp, List.map_cons, List.prod_cons, star_mul, List.reverse_cons,
      List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one] at ih ⊢
    rw [ih, genOp_genSwap]

/-- Unital $*$-subalgebra of $\mathcal{L}(G)$ generated by `P.G0` translations and `P.A0`
convolution operators. -/
noncomputable def opStarAlg : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  StarAlgebra.adjoin ℂ (Set.range (genOp μ D P))

lemma opStarAlg_le_leftRegularVNA :
    (opStarAlg μ D P : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⊆ leftRegularVNA μ := by
  have hle : opStarAlg μ D P ≤ (leftRegularVNA μ).toStarSubalgebra := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact genOp_mem_leftRegularVNA μ D P a
  exact fun x hx ↦ hle hx

lemma leftRegularRep_mem_opStarAlg (g : P.G0) :
    (leftRegularRep μ g.1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ opStarAlg μ D P :=
  StarAlgebra.subset_adjoin ℂ _ ⟨Sum.inl g, rfl⟩

lemma leftConvOp_mem_opStarAlg (k : ℕ) :
    leftConvOp μ (P.A0 k) ∈ opStarAlg μ D P :=
  StarAlgebra.subset_adjoin ℂ _ ⟨Sum.inr (Sum.inl k), rfl⟩

lemma opStarAlg_eq_span_wordOp :
    (opStarAlg μ D P : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
      (Submodule.span ℂ (Set.range (wordOp μ D P)) : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  let W : Submodule ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := Submodule.span ℂ (Set.range (wordOp μ D P))
  have h1 : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ W := Submodule.subset_span ⟨[], rfl⟩
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem W r ha) hx
    rintro _ ⟨l₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem W r ha) hy
    rintro _ ⟨l₂, rfl⟩
    exact Submodule.subset_span ⟨l₁ ++ l₂, wordOp_append μ D P l₁ l₂⟩
  have hstar : ∀ x ∈ W, star x ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [star_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [star_smul]; exact Submodule.smul_mem W (star r) ha) hx
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l.reverse.map (genSwap μ D P), (star_wordOp μ D P l).symm⟩
  let WS : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    { carrier := W
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := h1
      add_mem' := fun hx hy ↦ W.add_mem hx hy
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem W r h1
      star_mem' := fun hx ↦ hstar _ hx }
  refine Set.Subset.antisymm ?_ ?_
  · have hle : opStarAlg μ D P ≤ WS := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨[a], by simp [wordOp]⟩
    exact fun x hx ↦ hle hx
  · have hle : W ≤ (opStarAlg μ D P).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      induction l with
      | nil => exact (opStarAlg μ D P).one_mem
      | cons a t ih =>
        simp only [wordOp, List.map_cons, List.prod_cons]
        exact (opStarAlg μ D P).mul_mem (StarAlgebra.subset_adjoin ℂ _ ⟨a, rfl⟩) ih
    exact fun x hx ↦ hle hx

/-- Unital $*$-subalgebra of $\mathcal{L}(G)$ generated by left translations from the countable
dense subgroup `P.G0`. -/
noncomputable def groupStarAlg : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  StarAlgebra.adjoin ℂ (Set.range fun g : P.G0 ↦ (leftRegularRep μ g.1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))

lemma groupStarAlg_le_opStarAlg : groupStarAlg μ D P ≤ opStarAlg μ D P := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨g, rfl⟩
  exact leftRegularRep_mem_opStarAlg μ D P g

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma leftRegularRep_mem_groupStarAlg (g : P.G0) :
    (leftRegularRep μ g.1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ groupStarAlg μ D P :=
  StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩

open scoped Pointwise in
/-- The bicommutant of `groupStarAlg μ D P` equals the left group von Neumann algebra
$\mathcal{L}(G)$, by strong continuity of the left regular representation and density of `P.G0`. -/
lemma groupStarAlg_centralizer_centralizer :
    (groupStarAlg μ D P : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).centralizer.centralizer =
      (leftRegularVNA μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  have hsub : (groupStarAlg μ D P : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⊆ leftRegularVNA μ :=
    fun x hx ↦ opStarAlg_le_leftRegularVNA μ D P (groupStarAlg_le_opStarAlg μ D P hx)
  have hcent_eq : (groupStarAlg μ D P : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).centralizer =
      ((leftRegularVNA μ).commutant : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
    refine Set.Subset.antisymm ?_ (fun T hT x hx ↦
      VonNeumannAlgebra.mem_commutant_iff.mp hT x (hsub hx))
    intro T hT
    let rg : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      Set.range fun g : G ↦ (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    have hcomm_coe : ((leftRegularVNA μ).commutant : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
        (rg ∪ star rg).centralizer :=
      VonNeumannAlgebra.coe_commutant_adjoin rg
    rw [hcomm_coe, Set.mem_centralizer_iff]
    have hcomm_G : ∀ g : G, (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * T =
        T * leftRegularRep μ g := by
      intro g
      ext1 ξ
      have hc₁ : Continuous fun x : G ↦ (leftRegularRep μ x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (T ξ) :=
        isStronglyContinuous_leftRegularRep μ (T ξ)
      have hc₂ : Continuous fun x : G ↦ T ((leftRegularRep μ x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ξ) :=
        T.continuous.comp (isStronglyContinuous_leftRegularRep μ ξ)
      have heq_on : Set.EqOn (fun x : G ↦ (leftRegularRep μ x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (T ξ))
          (fun x : G ↦ T ((leftRegularRep μ x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ξ)) (P.G0 : Set G) := by
        intro x hx
        have hcomm_x := hT _ (leftRegularRep_mem_groupStarAlg μ D P ⟨x, hx⟩)
        exact congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) hcomm_x
      exact congrFun (hc₁.ext_on P.G0_dense hc₂ heq_on) g
    rintro S (⟨g, rfl⟩ | ⟨g, hg⟩)
    · exact hcomm_G g
    · have hS : S = leftRegularRep μ g⁻¹ := by
        rw [← star_star S, ← hg, star_leftRegularRep μ g]
      rw [hS]; exact hcomm_G g⁻¹
  rw [hcent_eq, ← VonNeumannAlgebra.coe_commutant, (leftRegularVNA μ).commutant_commutant]

/-- **Bounded Kaplansky sequential approximation**: every operator $T \in \mathcal{L}(G)$ is the
strong-operator limit of a sequence in `groupStarAlg μ D P` with operator norm bounded by
$\|T\|$. -/
theorem exists_kaplansky_seq {target : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (htarget : target ∈ leftRegularVNA μ) :
    ∃ T : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      (∀ m, T m ∈ groupStarAlg μ D P) ∧
      (∀ m, ‖T m‖ ≤ ‖target‖) ∧
      ∀ ξ : Lp ℂ 2 μ, Tendsto (fun m ↦ T m ξ) atTop (𝓝 (target ξ)) := by
  by_cases h0 : target = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ zero_mem _, fun _ ↦ by simp, fun ξ ↦ ?_⟩
    subst h0; simp
  have hnorm_pos : 0 < ‖target‖ := norm_pos_iff.mpr h0
  let target' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ((‖target‖⁻¹ : ℝ) : ℂ) • target
  have htarget'_mem : target' ∈ (groupStarAlg μ D P : Set _).centralizer.centralizer := by
    rw [groupStarAlg_centralizer_centralizer μ D P]
    exact SMulMemClass.smul_mem _ htarget
  have htarget'_norm : ‖target'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (Lp ℂ 2 μ) (Lp ℂ 2 μ)
  have hcl : q target' ∈ closure (q '' ((groupStarAlg μ D P : Set _) ∩ Metric.closedBall 0 1)) := by
    rw [StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨target', ⟨htarget'_mem, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (Lp ℂ 2 μ) := secondCountableTopology_Lp μ 2
  obtain ⟨ξseq, hξseq_dense⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 μ)
  have hex : ∀ m : ℕ, ∃ S ∈ groupStarAlg μ D P, ‖S‖ ≤ 1 ∧
      ∀ k ≤ m, ‖S (ξseq k) - target' (ξseq k)‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    let U : Set (Lp ℂ 2 μ →Lₚₜ[ℂ] Lp ℂ 2 μ) :=
      ⋂ k ∈ Finset.range (m + 1),
        (fun A : Lp ℂ 2 μ →Lₚₜ[ℂ] Lp ℂ 2 μ ↦ A (ξseq k)) ⁻¹'
          Metric.ball (target' (ξseq k)) (1 / ((m : ℝ) + 1))
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun k _ ↦ Metric.isOpen_ball.preimage (continuous_eval_const (ξseq k))
    have hU_mem : q target' ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball]
      intro k _
      change dist (target' (ξseq k)) (target' (ξseq k)) < 1 / ((m : ℝ) + 1)
      rw [dist_self]
      positivity
    obtain ⟨_, hSU, S, ⟨hS_alg, hS_ball⟩, rfl⟩ :=
      mem_closure_iff.mp hcl U hU_open hU_mem
    refine ⟨S, hS_alg, ?_, fun k hk ↦ ?_⟩
    · rwa [Metric.mem_closedBall, dist_zero_right] at hS_ball
    · simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball] at hSU
      have hdist := hSU k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      change dist (S (ξseq k)) (target' (ξseq k)) < 1 / ((m : ℝ) + 1) at hdist
      rwa [dist_eq_norm] at hdist
  choose S hS_alg hS_norm hS_close using hex
  let T : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun m ↦ ((‖target‖ : ℝ) : ℂ) • S m
  refine ⟨T, fun m ↦ SMulMemClass.smul_mem _ (hS_alg m), fun m ↦ ?_, fun ξ ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
    exact (mul_le_mul_of_nonneg_left (hS_norm m) hnorm_pos.le).trans_eq (mul_one _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (3 * ‖target‖)
    have hδ_pos : 0 < δ := by positivity
    have hξ_cl : ξ ∈ closure (Set.range ξseq) := hξseq_dense ξ
    rw [Metric.mem_closure_iff] at hξ_cl
    obtain ⟨_, ⟨k, rfl⟩, hk_dist⟩ := hξ_cl δ hδ_pos
    rw [dist_eq_norm] at hk_dist
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * ‖target‖ / ε)
    refine ⟨max k N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hm_k : k ≤ m := le_trans (le_max_left k N) hm
    have hm_N : (N : ℝ) ≤ m := Nat.cast_le.mpr (le_trans (le_max_right k N) hm)
    have hmid : ‖T m (ξseq k) - target (ξseq k)‖ < ε / 3 := by
      have hscale : T m (ξseq k) - target (ξseq k) =
          ((‖target‖ : ℝ) : ℂ) • (S m (ξseq k) - target' (ξseq k)) := by
        simp only [T, target', smul_apply, smul_sub, smul_smul]
        have hmul : ((‖target‖ : ℝ) : ℂ) * ((‖target‖⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
        rw [hmul, one_smul]
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
      have hlt1 : ‖S m (ξseq k) - target' (ξseq k)‖ < 1 / ((m : ℝ) + 1) := hS_close m k hm_k
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt2 : ‖target‖ * (1 / ((m : ℝ) + 1)) < ε / 3 := by
        rw [mul_one_div, div_lt_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 3)]
        have hgt : 3 * ‖target‖ / ε < (m : ℝ) + 1 := hN.trans_le (by linarith)
        have hgt' := (div_lt_iff₀ hε).mp hgt
        linarith
      exact (mul_lt_mul_of_pos_left hlt1 hnorm_pos).trans hlt2
    have h1 : ‖T m (ξ - ξseq k)‖ < ε / 3 := by
      have hTm : ‖T m‖ ≤ ‖target‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
        exact (mul_le_mul_of_nonneg_left (hS_norm m) hnorm_pos.le).trans_eq (mul_one _)
      calc ‖T m (ξ - ξseq k)‖ ≤ ‖T m‖ * ‖ξ - ξseq k‖ := (T m).le_opNorm _
        _ ≤ ‖target‖ * ‖ξ - ξseq k‖ := mul_le_mul_of_nonneg_right hTm (norm_nonneg _)
        _ < ‖target‖ * δ := mul_lt_mul_of_pos_left hk_dist hnorm_pos
        _ = ε / 3 := by dsimp only [δ]; field_simp
    have h2 : ‖target (ξseq k - ξ)‖ < ε / 3 := by
      calc ‖target (ξseq k - ξ)‖ ≤ ‖target‖ * ‖ξseq k - ξ‖ := target.le_opNorm _
        _ = ‖target‖ * ‖ξ - ξseq k‖ := by rw [norm_sub_rev]
        _ < ‖target‖ * δ := mul_lt_mul_of_pos_left hk_dist hnorm_pos
        _ = ε / 3 := by dsimp only [δ]; field_simp
    have hdecomp : T m ξ - target ξ =
        T m (ξ - ξseq k) + (T m (ξseq k) - target (ξseq k)) + target (ξseq k - ξ) := by
      simp only [map_sub]; abel
    rw [hdecomp]
    calc ‖T m (ξ - ξseq k) + (T m (ξseq k) - target (ξseq k)) + target (ξseq k - ξ)‖
        ≤ ‖T m (ξ - ξseq k) + (T m (ξseq k) - target (ξseq k))‖ + ‖target (ξseq k - ξ)‖ :=
          norm_add_le _ _
      _ ≤ ‖T m (ξ - ξseq k)‖ + ‖T m (ξseq k) - target (ξseq k)‖ + ‖target (ξseq k - ξ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hmid) h2
      _ = ε := by ring

end OperatorAlgebras

section CenterAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

/-- Countable generating subset of $Z(\mathcal{L}(G))$ for the Type $I_d$ central summand:
contains $z_d$, `P.cApprox d`, and every matrix coordinate of every word operator in `opStarAlg`. -/
noncomputable def centerGenSet (d : Option ℕ) : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  {D.z d} ∪ Set.range (P.cApprox d) ∪
    Set.range (fun p : (DimIdx d × DimIdx d) × List (GenIdx μ D P) ↦
      D.matrixCoord d p.1.1 p.1.2 (wordOp μ D P p.2))

lemma centerGenSet_subset_center (d : Option ℕ) :
    centerGenSet μ D P d ⊆ (leftRegularVNA μ).center := by
  rintro T ((rfl | ⟨n, rfl⟩) | ⟨⟨⟨i, j⟩, l⟩, rfl⟩)
  · exact D.z_mem_center d
  · exact P.cApprox_center d n
  · exact D.matrixCoord_mem_center d i j (wordOp_mem_leftRegularVNA μ D P l)

lemma centerGenSet_countable (d : Option ℕ) : (centerGenSet μ D P d).Countable := by
  have _ : Countable P.G0 := P.G0_countable
  have _ : Countable (GenIdx μ D P) := inferInstance
  have _ : Countable (DimIdx d) := by
    cases d with
    | none => exact inferInstanceAs (Countable ℕ)
    | some n => exact inferInstanceAs (Countable (Fin (n + 1)))
  refine ((Set.countable_singleton _).union (Set.countable_range _)).union ?_
  exact Set.countable_range _

/-- Separable unital commutative C⋆-subalgebra of $Z(\mathcal{L}(G))$ generated by
`centerGenSet μ D P d`. -/
noncomputable def centerAlg (d : Option ℕ) : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (StarAlgebra.adjoin ℂ (centerGenSet μ D P d)).topologicalClosure

lemma centerAlg_subset_center (d : Option ℕ) :
    (centerAlg μ D P d : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⊆ (leftRegularVNA μ).center := by
  have hadj : StarAlgebra.adjoin ℂ (centerGenSet μ D P d) ≤
      ((leftRegularVNA μ).center).toStarSubalgebra :=
    StarAlgebra.adjoin_le (centerGenSet_subset_center μ D P d)
  have hcl : IsClosed (((leftRegularVNA μ).center : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))) :=
    isClosed_vna_coe (leftRegularVNA μ).center
  exact closure_minimal (fun x hx ↦ hadj hx) hcl

instance isClosed_centerAlg (d : Option ℕ) :
    IsClosed (centerAlg μ D P d : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance isMulCommutative_centerAlg (d : Option ℕ) :
    IsMulCommutative (centerAlg μ D P d) := by
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  exact (leftRegularVNA μ).mul_comm_of_mem_center
    (centerAlg_subset_center μ D P d a.2)
    ((leftRegularVNA μ).center_le (centerAlg_subset_center μ D P d b.2))

lemma z_mem_centerAlg (d : Option ℕ) : D.z d ∈ centerAlg μ D P d :=
  StarSubalgebra.le_topologicalClosure _ <|
    StarAlgebra.subset_adjoin ℂ _ (Or.inl (Or.inl rfl))

lemma cApprox_mem_centerAlg (d : Option ℕ) (n : ℕ) : P.cApprox d n ∈ centerAlg μ D P d :=
  StarSubalgebra.le_topologicalClosure _ <|
    StarAlgebra.subset_adjoin ℂ _ (Or.inl (Or.inr ⟨n, rfl⟩))

lemma matrixCoord_wordOp_mem_centerAlg (d : Option ℕ) (i j : DimIdx d)
    (l : List (GenIdx μ D P)) :
    D.matrixCoord d i j (wordOp μ D P l) ∈ centerAlg μ D P d :=
  StarSubalgebra.le_topologicalClosure _ <|
    StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨((i, j), l), rfl⟩)

/-- Every matrix coordinate of every operator in `opStarAlg μ D P` belongs to
`centerAlg μ D P d`. -/
lemma matrixCoord_mem_centerAlg (d : Option ℕ) (i j : DimIdx d)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ opStarAlg μ D P) :
    D.matrixCoord d i j T ∈ centerAlg μ D P d := by
  have hspan : T ∈ Submodule.span ℂ (Set.range (wordOp μ D P)) := by
    have hmem : T ∈ (opStarAlg μ D P : Set _) := hT
    rwa [opStarAlg_eq_span_wordOp μ D P] at hmem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨l, rfl⟩
    exact matrixCoord_wordOp_mem_centerAlg μ D P d i j l
  · rw [D.matrixCoord_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [D.matrixCoord_add]; exact add_mem hx hy
  · intro r x _ hx
    rw [D.matrixCoord_smul]; exact SMulMemClass.smul_mem r hx

instance separableSpace_centerAlg (d : Option ℕ) :
    TopologicalSpace.SeparableSpace (centerAlg μ D P d) := by
  let S : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := centerGenSet μ D P d
  let T : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := S ∪ star '' S
  have hT_cnt : T.Countable :=
    (centerGenSet_countable μ D P d).union ((centerGenSet_countable μ D P d).image star)
  have _ : Countable T := Set.countable_coe_iff.mpr hT_cnt
  let evalProd : List T → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun l ↦ (l.map Subtype.val).prod
  let evalComb : List ((ℚ × ℚ) × List T) → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun l ↦
    (l.map fun p ↦ ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) • evalProd p.2).sum
  have hQ_mem : ∀ l, evalComb l ∈ centerAlg μ D P d := fun l ↦ by
    induction l with
    | nil => simp [evalComb]
    | cons p t ih =>
      simp only [evalComb, List.map_cons, List.sum_cons]
      refine add_mem (SMulMemClass.smul_mem _ ?_) ih
      have hprod : evalProd p.2 ∈ centerAlg μ D P d := by
        induction p.2 with
        | nil => exact (centerAlg μ D P d).one_mem
        | cons a tl iht =>
          simp only [evalProd, List.map_cons, List.prod_cons]
          refine mul_mem ?_ iht
          rcases a.2 with ha | ⟨s, hs, hse⟩
          · exact StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ha)
          · rw [← hse]
            exact star_mem (StarSubalgebra.le_topologicalClosure _
              (StarAlgebra.subset_adjoin ℂ _ hs))
      exact hprod
  let Q : Set (centerAlg μ D P d) := Set.range fun l ↦ ⟨evalComb l, hQ_mem l⟩
  have hQ_cnt : Q.Countable := Set.countable_range _
  have hQ_dense_span : ∀ x ∈ Submodule.span ℂ (Set.range evalProd),
      x ∈ closure (Set.range evalComb) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l, rfl⟩
      exact subset_closure ⟨[((1, 0), l)], by simp [evalComb]⟩
    · exact subset_closure ⟨[], by simp [evalComb]⟩
    · intro a b _ _ ha hb
      rw [Metric.mem_closure_iff] at ha hb ⊢
      intro ε hε
      obtain ⟨_, ⟨l₁, rfl⟩, h1⟩ := ha (ε / 2) (half_pos hε)
      obtain ⟨_, ⟨l₂, rfl⟩, h2⟩ := hb (ε / 2) (half_pos hε)
      refine ⟨evalComb (l₁ ++ l₂), ⟨l₁ ++ l₂, rfl⟩, ?_⟩
      have hcat : evalComb (l₁ ++ l₂) = evalComb l₁ + evalComb l₂ := by
        simp [evalComb, List.map_append, List.sum_append]
      rw [hcat, dist_eq_norm]
      have hsub : a + b - (evalComb l₁ + evalComb l₂) = (a - evalComb l₁) + (b - evalComb l₂) := by
        abel
      rw [hsub]
      rw [dist_eq_norm] at h1 h2
      calc ‖(a - evalComb l₁) + (b - evalComb l₂)‖
          ≤ ‖a - evalComb l₁‖ + ‖b - evalComb l₂‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · intro r a _ ha
      rw [Metric.mem_closure_iff] at ha ⊢
      intro ε hε
      let δ₁ : ℝ := ε / (2 * (‖a‖ + 1))
      have hδ₁ : 0 < δ₁ := by positivity
      have hr_cl : r ∈ closure (Set.range fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        denseRange_ratComplex r
      rw [Metric.mem_closure_iff] at hr_cl
      obtain ⟨q, ⟨p, rfl⟩, hq⟩ := hr_cl δ₁ hδ₁
      let qC : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
      let δ₂ : ℝ := ε / (2 * (‖qC‖ + 1))
      have hδ₂ : 0 < δ₂ := by positivity
      obtain ⟨_, ⟨l, rfl⟩, hl⟩ := ha δ₂ hδ₂
      let l' : List ((ℚ × ℚ) × List T) := l.map fun x ↦
        ((p.1 * x.1.1 - p.2 * x.1.2, p.1 * x.1.2 + p.2 * x.1.1), x.2)
      refine ⟨evalComb l', ⟨l', rfl⟩, ?_⟩
      have hl'_eq : evalComb l' = qC • evalComb l := by
        dsimp only [l']
        clear hl
        induction l with
        | nil => simp [evalComb]
        | cons x t ih =>
          simp only [evalComb, List.map_cons, List.sum_cons, smul_add] at ih ⊢
          rw [ih]
          congr 1
          dsimp only [qC]
          rw [smul_smul]
          congr 1
          push_cast
          ring_nf
          simp only [Complex.I_sq]
          ring
      rw [hl'_eq, dist_eq_norm]
      rw [dist_eq_norm] at hq hl
      have hdecomp : r • a - qC • evalComb l = (r - qC) • a + qC • (a - evalComb l) := by
        rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      have hterm1 : ‖(r - qC) • a‖ < ε / 2 := by
        rw [norm_smul]
        calc ‖r - qC‖ * ‖a‖ ≤ ‖r - qC‖ * (‖a‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < δ₁ * (‖a‖ + 1) := mul_lt_mul_of_pos_right hq (by positivity)
          _ = ε / 2 := by dsimp only [δ₁]; field_simp
      have hterm2 : ‖qC • (a - evalComb l)‖ < ε / 2 := by
        rw [norm_smul]
        calc ‖qC‖ * ‖a - evalComb l‖ ≤ (‖qC‖ + 1) * ‖a - evalComb l‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖qC‖ + 1) * δ₂ := mul_lt_mul_of_pos_left hl (by positivity)
          _ = ε / 2 := by dsimp only [δ₂]; field_simp
      calc ‖(r - qC) • a + qC • (a - evalComb l)‖
          ≤ ‖(r - qC) • a‖ + ‖qC • (a - evalComb l)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
  have hadj_sub : (StarAlgebra.adjoin ℂ S : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⊆
      Submodule.span ℂ (Set.range evalProd) := by
    let W : Submodule ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := Submodule.span ℂ (Set.range evalProd)
    have h1 : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ W := Submodule.subset_span ⟨[], rfl⟩
    have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
      intro x hx y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem W r ha) hx
      rintro _ ⟨l₁, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem W r ha) hy
      rintro _ ⟨l₂, rfl⟩
      exact Submodule.subset_span ⟨l₁ ++ l₂, by simp [evalProd, List.prod_append]⟩
    have hstar_T : ∀ a : T, star (a.1) ∈ T := fun a ↦ by
      rcases a.2 with ha | ⟨s, hs, hse⟩
      · exact Or.inr ⟨a.1, ha, rfl⟩
      · rw [← hse, star_star]; exact Or.inl hs
    have hstar : ∀ x ∈ W, star x ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [star_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [star_smul]; exact Submodule.smul_mem W (star r) ha) hx
      rintro _ ⟨l, rfl⟩
      refine Submodule.subset_span ⟨l.reverse.map fun a ↦ ⟨star a.1, hstar_T a⟩, ?_⟩
      induction l with
      | nil => simp [evalProd]
      | cons a t ih =>
        simp only [evalProd, List.map_cons, List.prod_cons, star_mul, List.reverse_cons,
          List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one] at ih ⊢
        rw [ih]
    let WS : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      { carrier := W
        mul_mem' := fun hx hy ↦ hmul _ hx _ hy
        one_mem' := h1
        add_mem' := fun hx hy ↦ W.add_mem hx hy
        zero_mem' := W.zero_mem
        algebraMap_mem' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem W r h1
        star_mem' := fun hx ↦ hstar _ hx }
    have hle : StarAlgebra.adjoin ℂ S ≤ WS := StarAlgebra.adjoin_le fun s hs ↦
      Submodule.subset_span ⟨[⟨s, Or.inl hs⟩], by simp [evalProd]⟩
    exact fun x hx ↦ hle hx
  have hQ_dense : Dense Q := by
    intro a
    have ha_cl : (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ closure (Set.range evalComb) :=
      closure_minimal (fun x hx ↦ hQ_dense_span x (hadj_sub hx)) isClosed_closure a.2
    rw [Metric.mem_closure_iff] at ha_cl ⊢
    intro ε hε
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := ha_cl ε hε
    exact ⟨⟨evalComb l, hQ_mem l⟩, ⟨l, rfl⟩, hl⟩
  exact ⟨⟨Q, hQ_cnt, hQ_dense⟩⟩

/-- Countable dense sequence in the separable central C⋆-subalgebra `centerAlg μ D P d`. -/
noncomputable def centerGenSeq (d : Option ℕ) : ℕ → centerAlg μ D P d :=
  let _ : Nonempty (centerAlg μ D P d) := ⟨0⟩
  (TopologicalSpace.exists_dense_seq (centerAlg μ D P d)).choose

lemma denseRange_centerGenSeq (d : Option ℕ) : DenseRange (centerGenSeq μ D P d) := by
  let _ : Nonempty (centerAlg μ D P d) := ⟨0⟩
  exact (TopologicalSpace.exists_dense_seq (centerAlg μ D P d)).choose_spec

end CenterAlgebra

section CentralSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

/-- The Gelfand spectrum (character space) of `centerAlg μ D P d`, carrying its weak-* topology
and Borel measurable space. -/
def CenterSpec (d : Option ℕ) : Type u :=
  WeakDual.characterSpace ℂ (centerAlg μ D P d)

instance instTopologicalSpaceCenterSpec (d : Option ℕ) :
    TopologicalSpace (CenterSpec μ D P d) :=
  inferInstanceAs (TopologicalSpace (WeakDual.characterSpace ℂ (centerAlg μ D P d)))

instance instCompactSpaceCenterSpec (d : Option ℕ) :
    CompactSpace (CenterSpec μ D P d) :=
  inferInstanceAs (CompactSpace (WeakDual.characterSpace ℂ (centerAlg μ D P d)))

instance instT2SpaceCenterSpec (d : Option ℕ) :
    T2Space (CenterSpec μ D P d) :=
  inferInstanceAs (T2Space (WeakDual.characterSpace ℂ (centerAlg μ D P d)))

instance instMeasurableSpaceCenterSpec (d : Option ℕ) :
    MeasurableSpace (CenterSpec μ D P d) :=
  borel (CenterSpec μ D P d)

instance instBorelSpaceCenterSpec (d : Option ℕ) :
    BorelSpace (CenterSpec μ D P d) :=
  ⟨rfl⟩

/-- Coerce a point of `CenterSpec μ D P d` to its underlying character in `characterSpace`. -/
def CenterSpec.toChar {d : Option ℕ} (ω : CenterSpec μ D P d) :
    WeakDual.characterSpace ℂ (centerAlg μ D P d) :=
  ω

noncomputable instance instCoeFunCenterSpec (d : Option ℕ) :
    CoeFun (CenterSpec μ D P d) (fun _ ↦ centerAlg μ D P d → ℂ) :=
  ⟨fun ω a ↦ CenterSpec.toChar μ D P ω a⟩

@[simp]
lemma CenterSpec.apply_one {d : Option ℕ} (ω : CenterSpec μ D P d) : ω 1 = 1 :=
  map_one (CenterSpec.toChar μ D P ω)

@[simp]
lemma CenterSpec.apply_zero {d : Option ℕ} (ω : CenterSpec μ D P d) : ω 0 = 0 :=
  map_zero (CenterSpec.toChar μ D P ω)

@[simp]
lemma CenterSpec.apply_add {d : Option ℕ} (ω : CenterSpec μ D P d) (a b : centerAlg μ D P d) :
    ω (a + b) = ω a + ω b :=
  map_add (CenterSpec.toChar μ D P ω) a b

@[simp]
lemma CenterSpec.apply_sub {d : Option ℕ} (ω : CenterSpec μ D P d) (a b : centerAlg μ D P d) :
    ω (a - b) = ω a - ω b :=
  map_sub (CenterSpec.toChar μ D P ω) a b

@[simp]
lemma CenterSpec.apply_mul {d : Option ℕ} (ω : CenterSpec μ D P d) (a b : centerAlg μ D P d) :
    ω (a * b) = ω a * ω b :=
  map_mul (CenterSpec.toChar μ D P ω) a b

lemma CenterSpec.apply_smul {d : Option ℕ} (ω : CenterSpec μ D P d) (c : ℂ)
    (a : centerAlg μ D P d) :
    ω (c • a) = c * ω a :=
  map_smul (CenterSpec.toChar μ D P ω) c a

@[simp]
lemma CenterSpec.apply_star {d : Option ℕ} (ω : CenterSpec μ D P d) (a : centerAlg μ D P d) :
    ω (star a) = star (ω a) :=
  map_star (CenterSpec.toChar μ D P ω) a

lemma CenterSpec.continuous_apply {d : Option ℕ} (a : centerAlg μ D P d) :
    Continuous (fun ω : CenterSpec μ D P d ↦ ω a) :=
  (gelfandTransform ℂ (centerAlg μ D P d) a).continuous

lemma CenterSpec.measurable_apply {d : Option ℕ} (a : centerAlg μ D P d) :
    Measurable (fun ω : CenterSpec μ D P d ↦ ω a) :=
  (CenterSpec.continuous_apply μ D P a).measurable

lemma CenterSpec.norm_apply_le {d : Option ℕ} (ω : CenterSpec μ D P d) (a : centerAlg μ D P d) :
    ‖ω a‖ ≤ ‖a‖ := by
  have h1 : ‖gelfandTransform ℂ (centerAlg μ D P d) a (CenterSpec.toChar μ D P ω)‖ ≤
      ‖gelfandTransform ℂ (centerAlg μ D P d) a‖ :=
    ContinuousMap.norm_coe_le_norm _ _
  have h2 : ‖gelfandTransform ℂ (centerAlg μ D P d) a‖ = ‖a‖ :=
    (gelfandTransform_isometry (A := centerAlg μ D P d)).norm_map_of_map_zero (map_zero _) a
  exact h1.trans_eq h2

/-- Evaluation at the dense sequence `centerGenSeq` embeds `CenterSpec μ D P d` as a closed
subset of `ℕ → ℂ`, making `CenterSpec μ D P d` a Polish (hence Standard Borel) space. -/
instance instPolishSpaceCenterSpec (d : Option ℕ) : PolishSpace (CenterSpec μ D P d) := by
  let ι : CenterSpec μ D P d → (ℕ → ℂ) := fun ω n ↦ ω (centerGenSeq μ D P d n)
  have hcont : Continuous ι := continuous_pi fun n ↦ CenterSpec.continuous_apply μ D P _
  have hinj : Function.Injective ι := by
    intro ω₁ ω₂ h
    have heq_on : ∀ n, CenterSpec.toChar μ D P ω₁ (centerGenSeq μ D P d n) =
        CenterSpec.toChar μ D P ω₂ (centerGenSeq μ D P d n) :=
      fun n ↦ congrFun h n
    have hcont₁ : Continuous (fun a : centerAlg μ D P d ↦ CenterSpec.toChar μ D P ω₁ a) :=
      map_continuous (CenterSpec.toChar μ D P ω₁)
    have hcont₂ : Continuous (fun a : centerAlg μ D P d ↦ CenterSpec.toChar μ D P ω₂ a) :=
      map_continuous (CenterSpec.toChar μ D P ω₂)
    have hfun : (fun a : centerAlg μ D P d ↦ CenterSpec.toChar μ D P ω₁ a) =
        (fun a : centerAlg μ D P d ↦ CenterSpec.toChar μ D P ω₂ a) :=
      hcont₁.ext_on (denseRange_centerGenSeq μ D P d) hcont₂ (by rintro _ ⟨n, rfl⟩; exact heq_on n)
    exact DFunLike.ext (CenterSpec.toChar μ D P ω₁) (CenterSpec.toChar μ D P ω₂) (congrFun hfun)
  exact (hcont.isClosedEmbedding hinj).polishSpace

/-- Disjoint union of the Type $I_d$ central spectra over all $d : \mathrm{Option}\,\mathbb{N}$. -/
abbrev TotalSpec : Type u := Σ d : Option ℕ, CenterSpec μ D P d

instance instPolishSpaceTotalSpec : PolishSpace (TotalSpec μ D P) :=
  ⟨⟩

instance instBorelSpaceTotalSpec : BorelSpace (TotalSpec μ D P) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    have hs_eq : s = ⋃ d : Option ℕ, Sigma.mk d '' (Sigma.mk d ⁻¹' s) := by
      ext ⟨d, ω⟩
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨d, ω, h, rfl⟩, by rintro ⟨_, _, h, heq⟩; cases heq; exact h⟩
    have hpre : ∀ d : Option ℕ, MeasurableSet (Sigma.mk d ⁻¹' s) := fun d ↦
      MeasurableSpace.measurableSet_iInf.mp hs d
    let _ : MeasurableSpace (TotalSpec μ D P) := borel (TotalSpec μ D P)
    have _ : BorelSpace (TotalSpec μ D P) := ⟨rfl⟩
    rw [hs_eq]
    refine MeasurableSet.iUnion fun d ↦ ?_
    exact (Topology.IsOpenEmbedding.sigmaMk (i := d)).measurableEmbedding.measurableSet_image.mpr
      (hpre d)
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    change MeasurableSet[⨅ d, MeasurableSpace.map (Sigma.mk d) _] U
    rw [MeasurableSpace.measurableSet_iInf]
    intro d
    exact (hU.preimage continuous_sigmaMk).measurableSet

instance instStandardBorelSpaceTotalSpec : StandardBorelSpace (TotalSpec μ D P) :=
  inferInstance

end CentralSpectrum

section SpectralMeasureSection

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

lemma exists_specMeasure (d : Option ℕ) :
    ∃ ν : Measure (CenterSpec μ D P d), IsFiniteMeasure ν ∧
      ∀ a : centerAlg μ D P d,
        ⟪P.ζ d, (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)⟫_ℂ = ∫ ω, ω a ∂ν := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ (centerAlg μ D P d)) :=
    borel (WeakDual.characterSpace ℂ (centerAlg μ D P d))
  have _ : BorelSpace (WeakDual.characterSpace ℂ (centerAlg μ D P d)) := ⟨rfl⟩
  obtain ⟨ν, hfin, _, hint⟩ :=
    StarSubalgebra.exists_isFiniteMeasure_integral_characterSpace_eq_inner
      (centerAlg μ D P d) (P.ζ d)
  exact ⟨ν, hfin, hint⟩

/-- Finite Borel spectral measure on `CenterSpec μ D P d` representing the positive vector
functional $a \mapsto \langle \zeta_d, a \zeta_d \rangle$. -/
noncomputable def specMeasure (d : Option ℕ) : Measure (CenterSpec μ D P d) :=
  (exists_specMeasure μ D P d).choose

instance isFiniteMeasure_specMeasure (d : Option ℕ) :
    IsFiniteMeasure (specMeasure μ D P d) :=
  (exists_specMeasure μ D P d).choose_spec.1

lemma integral_eval_eq_inner (d : Option ℕ) (a : centerAlg μ D P d) :
    ∫ ω, ω a ∂(specMeasure μ D P d) = ⟪P.ζ d, (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)⟫_ℂ :=
  ((exists_specMeasure μ D P d).choose_spec.2 a).symm

lemma integral_norm_sq_eq_norm_apply_sq (d : Option ℕ) (a : centerAlg μ D P d) :
    ∫ ω, ‖ω a‖ ^ 2 ∂(specMeasure μ D P d) = ‖(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2 := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ (centerAlg μ D P d)) :=
    borel (WeakDual.characterSpace ℂ (centerAlg μ D P d))
  exact StarSubalgebra.integral_norm_sq_eq_norm_apply_sq (centerAlg μ D P d)
    (fun b ↦ (integral_eval_eq_inner μ D P d b).symm) a

/-- The central projection $z_d$ evaluates to $1$ almost everywhere with respect to
`specMeasure μ D P d`. -/
lemma ae_eval_z_eq_one (d : Option ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1 := by
  let a : centerAlg μ D P d := 1 - ⟨D.z d, z_mem_centerAlg μ D P d⟩
  have hkill : (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) = 0 := by
    have hz_corner : D.z d * cornerProj μ D d = cornerProj μ D d := by
      change D.z d * (D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)) =
        D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)
      rw [← mul_assoc, D.z_mul_p d (dimIdxZero d)]
    have hz_ζ : D.z d (P.ζ d) = P.ζ d := by
      calc D.z d (P.ζ d) = D.z d (cornerProj μ D d (P.ζ d)) := by rw [P.ζ_corner d]
        _ = (D.z d * cornerProj μ D d) (P.ζ d) := rfl
        _ = cornerProj μ D d (P.ζ d) := by rw [hz_corner]
        _ = P.ζ d := P.ζ_corner d
    change (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) - D.z d (P.ζ d) = 0
    simp [hz_ζ]
  have hint0 : ∫ ω, ‖ω a‖ ^ 2 ∂(specMeasure μ D P d) = 0 := by
    rw [integral_norm_sq_eq_norm_apply_sq μ D P d a, hkill, norm_zero, zero_pow two_ne_zero]
  have hcont : Continuous (fun ω : CenterSpec μ D P d ↦ ‖ω a‖ ^ 2) :=
    ((CenterSpec.continuous_apply μ D P a).norm).pow 2
  have hae0 : (fun ω : CenterSpec μ D P d ↦ ‖ω a‖ ^ 2) =ᵐ[specMeasure μ D P d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
  filter_upwards [hae0] with ω hω
  have h0 : ‖ω a‖ = 0 := sq_eq_zero_iff.mp hω
  have hsub0 : (1 : ℂ) - ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 0 := by
    simpa [a] using norm_eq_zero.mp h0
  exact (sub_eq_zero.mp hsub0).symm

/-- **Continuous positivity criterion on `CenterSpec`**: if a continuous real function $\psi$
satisfies $\int |\omega(a)|^2 \psi(\omega)\,d\nu \ge 0$ for every $a \in \mathrm{centerAlg}$,
then $\psi \ge 0$ almost everywhere. -/
lemma ae_nonneg_of_forall_integral_norm_sq_mul_nonneg (d : Option ℕ)
    (ψ : C(CenterSpec μ D P d, ℝ))
    (h : ∀ a : centerAlg μ D P d, 0 ≤ ∫ ω, ‖ω a‖ ^ 2 * ψ ω ∂(specMeasure μ D P d)) :
    ∀ᵐ ω ∂(specMeasure μ D P d), 0 ≤ ψ ω := by
  let g : C(CenterSpec μ D P d, ℝ) := ⟨fun ω ↦ Real.sqrt (max (-ψ ω) 0),
    ((ψ.continuous.neg.max continuous_const)).sqrt⟩
  let gC : C(WeakDual.characterSpace ℂ (centerAlg μ D P d), ℂ) :=
    ⟨fun ω ↦ (g ω : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  let a : centerAlg μ D P d := (gelfandStarTransform (centerAlg μ D P d)).symm gC
  have ha_eval : ∀ ω : CenterSpec μ D P d, ω a = (Real.sqrt (max (-ψ ω) 0) : ℂ) := fun ω ↦ by
    have h1 := ContinuousMap.congr_fun
      ((gelfandStarTransform (centerAlg μ D P d)).apply_symm_apply gC)
      (CenterSpec.toChar μ D P ω)
    exact h1
  have hnorm_sq : ∀ ω : CenterSpec μ D P d, ‖ω a‖ ^ 2 = max (-ψ ω) 0 := fun ω ↦ by
    rw [ha_eval ω, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (le_max_right _ _)]
  have hneg_prod : ∀ ω : CenterSpec μ D P d,
      ‖ω a‖ ^ 2 * ψ ω = -(max (-ψ ω) 0) ^ 2 := fun ω ↦ by
    rw [hnorm_sq ω]
    by_cases hψ : ψ ω ≤ 0
    · have hmax : max (-ψ ω) 0 = -ψ ω := max_eq_left (by linarith)
      rw [hmax]; ring
    · have hmax : max (-ψ ω) 0 = 0 := max_eq_right (by linarith)
      rw [hmax]; ring
  have hint_nonpos : ∫ ω, (max (-ψ ω) 0) ^ 2 ∂(specMeasure μ D P d) ≤ 0 := by
    have h0 := h a
    simp_rw [hneg_prod, integral_neg] at h0
    linarith
  have hcont : Continuous (fun ω : CenterSpec μ D P d ↦ (max (-ψ ω) 0) ^ 2) :=
    ((ψ.continuous.neg.max continuous_const)).pow 2
  have hint_nonneg : 0 ≤ ∫ ω, (max (-ψ ω) 0) ^ 2 ∂(specMeasure μ D P d) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hint_zero : ∫ ω, (max (-ψ ω) 0) ^ 2 ∂(specMeasure μ D P d) = 0 :=
    le_antisymm hint_nonpos hint_nonneg
  have hae0 : (fun ω : CenterSpec μ D P d ↦ (max (-ψ ω) 0) ^ 2) =ᵐ[specMeasure μ D P d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_zero
  filter_upwards [hae0] with ω hω
  have hm0 : max (-ψ ω) 0 = 0 := sq_eq_zero_iff.mp hω
  have hle : -ψ ω ≤ 0 := (le_max_left (-ψ ω) 0).trans_eq hm0
  linarith

end SpectralMeasureSection

section MulBoundedHelper

private lemma mulBounded_memLp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (φ : Ω → ℂ) (hφm : AEStronglyMeasurable φ ν) (C : ℝ) (hφb : ∀ ω, ‖φ ω‖ ≤ C)
    (f : Lp ℂ 2 ν) : MemLp (fun ω ↦ φ ω * f ω) 2 ν := by
  refine ((Lp.memLp f).norm.const_mul C).mono'
    (hφm.mul (Lp.aestronglyMeasurable f)) (.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hφb ω) (norm_nonneg _)

private noncomputable def mulBoundedCLM {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (φ : Ω → ℂ) (hφm : AEStronglyMeasurable φ ν) (C : ℝ) (hC : 0 ≤ C) (hφb : ∀ ω, ‖φ ω‖ ≤ C) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (mulBounded_memLp ν φ hφm C hφb f).toLp (fun ω ↦ φ ω * f ω)
       map_add' := fun f g ↦ by
         refine Lp.ext ?_
         filter_upwards [(mulBounded_memLp ν φ hφm C hφb (f + g)).coeFn_toLp,
           (mulBounded_memLp ν φ hφm C hφb f).coeFn_toLp,
           (mulBounded_memLp ν φ hφm C hφb g).coeFn_toLp,
           Lp.coeFn_add f g,
           Lp.coeFn_add ((mulBounded_memLp ν φ hφm C hφb f).toLp _)
             ((mulBounded_memLp ν φ hφm C hφb g).toLp _)] with ω h1 h2 h3 h4 h5
         rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
       map_smul' := fun c f ↦ by
         refine Lp.ext ?_
         filter_upwards [(mulBounded_memLp ν φ hφm C hφb (c • f)).coeFn_toLp,
           (mulBounded_memLp ν φ hφm C hφb f).coeFn_toLp,
           Lp.coeFn_smul c f,
           Lp.coeFn_smul c ((mulBounded_memLp ν φ hφm C hφb f).toLp _)] with ω h1 h2 h3 h4
         simp only [RingHom.id_apply] at h4 ⊢
         rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
         ring } : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    C fun f ↦ by
      change ‖(mulBounded_memLp ν φ hφm C hφb f).toLp (fun ω ↦ φ ω * f ω)‖ ≤ C * ‖f‖
      rw [Lp.norm_toLp _ (mulBounded_memLp ν φ hφm C hφb f), Lp.norm_def]
      have hle : eLpNorm (fun ω ↦ φ ω * f ω) 2 ν ≤ eLpNorm (C • (f : Ω → ℂ)) 2 ν := by
        refine eLpNorm_mono (hφm.mul (Lp.aestronglyMeasurable f)) fun ω ↦ ?_
        rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hφb ω) (norm_nonneg _)
      have hsmul : eLpNorm (C • (f : Ω → ℂ)) 2 ν = ENNReal.ofReal C * eLpNorm f 2 ν := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
      have hle' := hle.trans_eq hsmul
      calc (eLpNorm (fun ω ↦ φ ω * f ω) 2 ν).toReal
          ≤ (ENNReal.ofReal C * eLpNorm f 2 ν).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle'
        _ = C * (eLpNorm f 2 ν).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private lemma mulBoundedCLM_coeFn {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (φ : Ω → ℂ) (hφm : AEStronglyMeasurable φ ν) (C : ℝ) (hC : 0 ≤ C) (hφb : ∀ ω, ‖φ ω‖ ≤ C)
    (f : Lp ℂ 2 ν) :
    mulBoundedCLM ν φ hφm C hC hφb f =ᵐ[ν] fun ω ↦ φ ω * f ω :=
  (mulBounded_memLp ν φ hφm C hφb f).coeFn_toLp

end MulBoundedHelper

section SpecIsoSection

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

lemma cornerSpace_apply_mem_of_centerAlg (d : Option ℕ) (a : centerAlg μ D P d)
    {ξ : Lp ℂ 2 μ} (hξ : ξ ∈ cornerSpace μ D d) :
    (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ξ ∈ cornerSpace μ D d := by
  have ha_c : (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ (leftRegularVNA μ).center :=
    centerAlg_subset_center μ D P d a.2
  have hcomm_p := (leftRegularVNA μ).mul_comm_of_mem_center ha_c (D.p_mem d (dimIdxZero d))
  have hcomm_q :=
    comm_rightProj_of_mem_left μ D ((leftRegularVNA μ).center_le ha_c) d (dimIdxZero d)
  have hcomm : (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * cornerProj μ D d =
      cornerProj μ D d * (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
    change (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) *
        (D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)) =
      (D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)) *
        (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    rw [← mul_assoc, hcomm_p, mul_assoc, hcomm_q, ← mul_assoc]
  obtain ⟨y, rfl⟩ := hξ
  exact ⟨(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) y, by
    exact (congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T y) hcomm).symm⟩

/-- Evaluation map $a \mapsto a\zeta_d$ from `centerAlg μ D P d` into `cornerSpace μ D d`. -/
noncomputable def centerEvalMap (d : Option ℕ) : centerAlg μ D P d →ₗ[ℂ] cornerSpace μ D d where
  toFun a := ⟨(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d),
    cornerSpace_apply_mem_of_centerAlg μ D P d a ⟨P.ζ d, P.ζ_corner d⟩⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)

lemma centerEvalMap_denseRange (d : Option ℕ) : DenseRange (centerEvalMap μ D P d) := by
  intro ξ
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := P.cApprox_dense d ξ.1 ξ.2 ε hε
  let a : centerAlg μ D P d := ⟨P.cApprox d n, cApprox_mem_centerAlg μ D P d n⟩
  refine ⟨centerEvalMap μ D P d a, ⟨a, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
  exact hn

/-- Gelfand evaluation map `centerAlg μ D P d →ₗ[ℂ] C(CenterSpec μ D P d, ℂ)`. -/
noncomputable def centerGelfandHom (d : Option ℕ) :
    centerAlg μ D P d →ₗ[ℂ] C(CenterSpec μ D P d, ℂ) where
  toFun a := ⟨fun ω ↦ ω a, CenterSpec.continuous_apply μ D P a⟩
  map_add' a b := by ext ω; exact CenterSpec.apply_add μ D P ω a b
  map_smul' c a := by ext ω; exact CenterSpec.apply_smul μ D P ω c a

omit [μ.IsMulRightInvariant] in
lemma norm_toLp_gelfand_eq (d : Option ℕ) (a : centerAlg μ D P d) :
    ‖ContinuousMap.toLp 2 (specMeasure μ D P d) ℂ (centerGelfandHom μ D P d a)‖ =
      ‖(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let g : Lp ℂ 2 (specMeasure μ D P d) :=
    ContinuousMap.toLp 2 (specMeasure μ D P d) ℂ (centerGelfandHom μ D P d a)
  have hsq : ‖g‖ ^ 2 = ‖(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2 := by
    have hinner : ⟪g, g⟫_ℂ = ∫ ω, ⟪g ω, g ω⟫_ℂ ∂(specMeasure μ D P d) :=
      L2.inner_def (𝕜 := ℂ) g g
    have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := specMeasure μ D P d) (𝕜 := ℂ)
      (centerGelfandHom μ D P d a)
    have hgg : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_pow]
    have hre : ((‖g‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖ω a‖ ^ 2 ∂(specMeasure μ D P d) : ℝ) : ℂ) := by
      rw [← hgg, hinner]
      have hcongr : ∫ ω, ⟪g ω, g ω⟫_ℂ ∂(specMeasure μ D P d) =
          ∫ ω, ((‖ω a‖ ^ 2 : ℝ) : ℂ) ∂(specMeasure μ D P d) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        change g ω = ω a at hω
        rw [hω]
        simp [Complex.ofReal_pow]
      rw [hcongr, integral_complex_ofReal]
    have hreal : ‖g‖ ^ 2 = ∫ ω, ‖ω a‖ ^ 2 ∂(specMeasure μ D P d) := by exact_mod_cast hre
    rw [hreal, integral_norm_sq_eq_norm_apply_sq μ D P d a]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric spectral diagonalization $H_{d,0,0} \to_{\mathrm{li}} L^2(\mathrm{CenterSpec}_d,
\nu_d)$ sending $a \zeta_d$ to the Gelfand transform of $a$. -/
noncomputable def specIso (d : Option ℕ) :
    cornerSpace μ D d →ₗᵢ[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let gelfandL2 : centerAlg μ D P d →ₗ[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
    (ContinuousMap.toLp 2 (specMeasure μ D P d) ℂ).toLinearMap.comp
      (centerGelfandHom μ D P d)
  gelfandL2.extendOfIsometry (centerEvalMap_denseRange μ D P d)
    (fun a ↦ norm_toLp_gelfand_eq μ D P d a)

lemma specIso_apply_centerAlg_zeta (d : Option ℕ) (a : centerAlg μ D P d) :
    specIso μ D P d (centerEvalMap μ D P d a) =ᵐ[specMeasure μ D P d] fun ω ↦ ω a := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let gelfandL2 : centerAlg μ D P d →ₗ[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
    (ContinuousMap.toLp 2 (specMeasure μ D P d) ℂ).toLinearMap.comp
      (centerGelfandHom μ D P d)
  have heq : specIso μ D P d (centerEvalMap μ D P d a) =
      ContinuousMap.toLp 2 (specMeasure μ D P d) ℂ (centerGelfandHom μ D P d a) :=
    gelfandL2.extendOfIsometry_eq (centerEvalMap_denseRange μ D P d)
      (fun b ↦ norm_toLp_gelfand_eq μ D P d b) a
  rw [heq]
  exact ContinuousMap.coeFn_toLp (p := 2) (μ := specMeasure μ D P d) (𝕜 := ℂ)
    (centerGelfandHom μ D P d a)

/-- Diagonalization intertwining: `specIso μ D P d` intertwines the action of `a : centerAlg` on
`cornerSpace μ D d` with pointwise multiplication by `ω ↦ ω a` in `L²(specMeasure μ D P d)`. -/
lemma specIso_apply_centerAlg (d : Option ℕ) (a : centerAlg μ D P d) (ξ : cornerSpace μ D d) :
    specIso μ D P d ⟨(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ξ.1,
      cornerSpace_apply_mem_of_centerAlg μ D P d a ξ.2⟩ =ᵐ[specMeasure μ D P d]
      fun ω ↦ ω a * specIso μ D P d ξ ω := by
  let actA : cornerSpace μ D d →L[ℂ] cornerSpace μ D d :=
    LinearMap.mkContinuous
      ({ toFun := fun η ↦ ⟨(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) η.1,
           cornerSpace_apply_mem_of_centerAlg μ D P d a η.2⟩
         map_add' := fun η₁ η₂ ↦ Subtype.ext (map_add (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) η₁.1 η₂.1)
         map_smul' := fun c η ↦ Subtype.ext (map_smul (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) c η.1) } :
        cornerSpace μ D d →ₗ[ℂ] cornerSpace μ D d)
      ‖(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ fun η ↦ (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).le_opNorm η.1
  let mulA : Lp ℂ 2 (specMeasure μ D P d) →L[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
    mulBoundedCLM (specMeasure μ D P d) (fun ω : CenterSpec μ D P d ↦ ω a)
      (CenterSpec.measurable_apply μ D P a).aestronglyMeasurable ‖a‖ (norm_nonneg a)
      (fun ω ↦ CenterSpec.norm_apply_le μ D P ω a)
  let L₁ : cornerSpace μ D d →L[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
    (specIso μ D P d).toContinuousLinearMap.comp actA
  let L₂ : cornerSpace μ D d →L[ℂ] Lp ℂ 2 (specMeasure μ D P d) :=
    mulA.comp (specIso μ D P d).toContinuousLinearMap
  have hL_eq : L₁ = L₂ := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    have heq_on : Set.EqOn L₁ L₂ (Set.range (centerEvalMap μ D P d)) := by
      rintro _ ⟨b, rfl⟩
      refine Lp.ext ?_
      have hL1_eval : L₁ (centerEvalMap μ D P d b) =
          specIso μ D P d (centerEvalMap μ D P d (a * b)) :=
        congrArg (specIso μ D P d) (Subtype.ext rfl)
      have h1 : L₁ (centerEvalMap μ D P d b) =ᵐ[specMeasure μ D P d] fun ω ↦ ω (a * b) := by
        rw [hL1_eval]
        exact specIso_apply_centerAlg_zeta μ D P d (a * b)
      have h2 : L₂ (centerEvalMap μ D P d b) =ᵐ[specMeasure μ D P d]
          fun ω ↦ ω a * (specIso μ D P d (centerEvalMap μ D P d b)) ω :=
        mulBoundedCLM_coeFn (specMeasure μ D P d) (fun ω : CenterSpec μ D P d ↦ ω a)
          (CenterSpec.measurable_apply μ D P a).aestronglyMeasurable ‖a‖ (norm_nonneg a)
          (fun ω ↦ CenterSpec.norm_apply_le μ D P ω a)
          (specIso μ D P d (centerEvalMap μ D P d b))
      have h3 := specIso_apply_centerAlg_zeta μ D P d b
      filter_upwards [h1, h2, h3] with ω hw1 hw2 hw3
      rw [hw1, hw2, hw3]
      exact map_mul (CenterSpec.toChar μ D P ω) a b
    exact congrFun (L₁.continuous.ext_on (centerEvalMap_denseRange μ D P d) L₂.continuous heq_on) η
  have hLξ : L₁ ξ = L₂ ξ := congrArg (fun T ↦ T ξ) hL_eq
  change L₁ ξ =ᵐ[specMeasure μ D P d] fun ω ↦ ω a * specIso μ D P d ξ ω
  rw [hLξ]
  exact mulBoundedCLM_coeFn (specMeasure μ D P d) (fun ω : CenterSpec μ D P d ↦ ω a)
    (CenterSpec.measurable_apply μ D P a).aestronglyMeasurable ‖a‖ (norm_nonneg a)
    (fun ω ↦ CenterSpec.norm_apply_le μ D P ω a) (specIso μ D P d ξ)

end SpecIsoSection

end Plancherel

end TopologicalGroup
