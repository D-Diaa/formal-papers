module

public import PaperLib.Analysis.Subadditive.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge

/-!
# Continuous Cut-Generating Functions, Sublinearity, $\ell_1$-Sphere Norm, and Cut Facets

Foundational theory for continuous cut-generating functions (CCGFs) on $\mathbb{R}^\iota$ and
$\mathbb{R}^n$, their minimality and extremality, sublinearity and Minkowski-gauge duality,
$\ell_1$-sphere functionals, and extreme cut inequalities on convex hulls:

1. **Continuous infinite relaxation and CCGFs**: ray-family feasible set $C_S(r^1,\dots,r^k)$
   (`continuousFeasibleSet`), matrix-column form $C_S(R)$ (`continuousMatrixFeasibleSet`), CCGFs
   (`IsContinuousCGF`), minimal CCGFs (`IsMinimalCCGF`), and extreme CCGFs (`IsExtremeCCGF`),
   with convexity, extreme-point equivalence, and unconditional minimality of extreme CCGFs.
2. **Sublinearity of minimal CCGFs**: subadditivity (`subadditive_of_isMinimalCCGF`), vanishing at
   $0$ (`map_zero_of_isMinimalCCGF`), positive homogeneity (`map_smul_of_isMinimalCCGF`),
   subadditivity-convexity equivalence (`subadditive_iff_convexOn_of_posHom`), and
   `Subadditive.IsSublinear`.
3. **$\ell_1$-norm, $\ell_1$-sphere functionals, and Minkowski gauge duality**: coordinate $\ell_1$
   norm (`l1Norm`), compact unit sphere (`l1Sphere`), $\ell_\infty$/$\ell_1$ duality, one-sided
   supremum (`l1SphereSup`) and two-sided norm (`l1SphereNorm`) and their coincidence on sublinear
   functions (`l1SphereSup_eq_l1SphereNorm_of_isSublinear`), continuity of sublinear functions on
   $\mathbb{R}^\iota$ (`[Finite ι]`), sublevel gauge recovery
   (`gauge_sublevel_eq_of_isSublinear_nonneg`), and `isContinuousCGF_gauge_iff`.
4. **Cut inequalities, extreme cuts, and facets**: valid cut inequalities $c \cdot s \ge 1$
   (`IsCutIneq`), extreme cut inequalities (`IsExtremeCutIneq`), convex-hull invariance, and
   full-rank active cut facets (`IsCutFacet`) implying extremality.
5. **Nontrivial separation witnesses**: explicit witnesses on $\mathbb{R}^2$ separating valid,
   minimal, and extreme CCGFs as well as cut inequalities, extreme cut inequalities, and facets.

## Main declarations

All declarations live in `namespace PaperLib.Optimization.CutGenerating`:

* `continuousFeasibleSet`, `continuousMatrixFeasibleSet`, `IsContinuousCGF`, `IsMinimalCCGF`,
  `IsExtremeCCGF`, `IsExtremeCCGF.isMinimalCCGF`, `isExtremeCCGF_iff_mem_extremePoints`.
* `subadditive_of_isMinimalCCGF`, `map_smul_of_isMinimalCCGF`, `map_zero_of_isMinimalCCGF`,
  `subadditive_iff_convexOn_of_posHom`, `convexOn_of_isMinimalCCGF`,
  `isSublinear_of_isMinimalCCGF`.
* `l1Norm`, `l1Sphere`, `l1SphereSup`, `l1SphereNorm`,
  `l1SphereSup_eq_l1SphereNorm_of_isSublinear`, `gauge_sublevel_eq_of_isSublinear_nonneg`,
  `isContinuousCGF_gauge_iff`.
* `IsCutIneq`, `IsExtremeCutIneq`, `IsCutFacet`,
  `linearIndependent_iff_affineIndependent_of_dotProduct_eq_one`, `IsCutFacet.isExtremeCutIneq`,
  `isCutFacet_convexHull_of_isCutFacet`.
-/

public section

open Matrix Set
open scoped NNReal Topology

namespace PaperLib.Optimization.CutGenerating

/-! ### 1. Continuous feasible sets and cut-generating functions -/

section ContinuousFeasibleAndCCGF

variable {ι : Type*}

/-- Continuous infinite relaxation feasible set
$C_S(r^1,\dots,r^k) = \{s \in \mathbb{R}_+^k \mid \sum_{i=1}^k s_i r^i \in S\}$. -/
def continuousFeasibleSet (S : Set (ι → ℝ)) {k : ℕ} (r : Fin k → ι → ℝ) :
    Set (Fin k → ℝ) :=
  {s | (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i) ∈ S}

theorem continuousFeasibleSet_def (S : Set (ι → ℝ)) {k : ℕ} (r : Fin k → ι → ℝ) :
    continuousFeasibleSet S r = {s | (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i) ∈ S} := by rfl

@[grind =] theorem mem_continuousFeasibleSet_iff {S : Set (ι → ℝ)} {k : ℕ}
    {r : Fin k → ι → ℝ} {s : Fin k → ℝ} :
    s ∈ continuousFeasibleSet S r ↔ (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i) ∈ S := Iff.rfl

/-- Matrix-column form $C_S(R) = \{s \in \mathbb{R}_+^k \mid R s \in S\}$ of the continuous
feasible set for $S \subseteq \mathbb{R}^n$ and $R \in M_{n \times k}(\mathbb{R})$. -/
def continuousMatrixFeasibleSet {n k : ℕ} (S : Set (Fin n → ℝ))
    (R : Matrix (Fin n) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  continuousFeasibleSet S (fun j i ↦ R i j)

theorem continuousMatrixFeasibleSet_def {n k : ℕ} (S : Set (Fin n → ℝ))
    (R : Matrix (Fin n) (Fin k) ℝ) :
    continuousMatrixFeasibleSet S R = continuousFeasibleSet S (fun j i ↦ R i j) := by rfl

/-- Linear combination of the columns of $R \in M_{n \times k}(\mathbb{R})$ with weights
$s \in \mathbb{R}^k$ equals the matrix-vector product $R s$. -/
theorem sum_smul_col_eq_mulVec {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) (s : Fin k → ℝ) :
    (∑ j : Fin k, s j • (fun i ↦ R i j)) = R *ᵥ s := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

@[grind =] theorem mem_continuousMatrixFeasibleSet_iff {n k : ℕ} {S : Set (Fin n → ℝ)}
    {R : Matrix (Fin n) (Fin k) ℝ} {s : Fin k → ℝ} :
    s ∈ continuousMatrixFeasibleSet S R ↔ (∀ j, 0 ≤ s j) ∧ R *ᵥ s ∈ S := by
  rw [continuousMatrixFeasibleSet_def, mem_continuousFeasibleSet_iff, sum_smul_col_eq_mulVec]

/-- A function $\psi : \mathbb{R}^\iota \to \mathbb{R}$ is a continuous cut-generating function
(CCGF) for $S \subseteq \mathbb{R}^\iota$ if $\sum_i \psi(r^i) s_i \ge 1$ for every finite ray
family $r : \mathrm{Fin}\,k \to \mathbb{R}^\iota$ and every $s \in C_S(r)$. -/
def IsContinuousCGF (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → ι → ℝ) (s : Fin k → ℝ),
    s ∈ continuousFeasibleSet S r → 1 ≤ ∑ i, ψ (r i) * s i

theorem isContinuousCGF_def (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) :
    IsContinuousCGF S ψ =
      ∀ (k : ℕ) (r : Fin k → ι → ℝ) (s : Fin k → ℝ),
        s ∈ continuousFeasibleSet S r → 1 ≤ ∑ i, ψ (r i) * s i := by rfl

@[grind =] theorem isContinuousCGF_iff {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsContinuousCGF S ψ ↔
      ∀ (k : ℕ) (r : Fin k → ι → ℝ) (s : Fin k → ℝ),
        s ∈ continuousFeasibleSet S r → 1 ≤ ∑ i, ψ (r i) * s i := Iff.rfl

/-- Matrix-column characterization of continuous cut-generating functions on $\mathbb{R}^n$. -/
theorem isContinuousCGF_iff_forall_continuousMatrixFeasibleSet {n : ℕ} {S : Set (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → ℝ} :
    IsContinuousCGF S ψ ↔
      ∀ (k : ℕ) (R : Matrix (Fin n) (Fin k) ℝ) (s : Fin k → ℝ),
        s ∈ continuousMatrixFeasibleSet S R →
          1 ≤ ∑ j : Fin k, ψ (fun i ↦ R i j) * s j := by
  rw [isContinuousCGF_iff]
  exact ⟨fun h k R s hs ↦ h k (fun j i ↦ R i j) s hs,
    fun h k r s hs ↦ h k (Matrix.of fun i j ↦ r j i) s hs⟩

/-- Every continuous cut-generating function for $S$ satisfies $\psi(r) \ge 1$ on $S$. -/
theorem IsContinuousCGF.one_le_of_mem {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsContinuousCGF S ψ) {r : ι → ℝ} (hr : r ∈ S) : 1 ≤ ψ r := by
  simpa using hψ 1 (fun _ ↦ r) (fun _ ↦ 1) ⟨fun _ ↦ zero_le_one, by simpa using hr⟩

/-- If $S$ admits any continuous cut-generating function, then $0 \notin S$. -/
theorem IsContinuousCGF.zero_notMem {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsContinuousCGF S ψ) : (0 : ι → ℝ) ∉ S := fun h0 ↦ by
  have h1 := hψ 0 Fin.elim0 Fin.elim0 ⟨fun i ↦ Fin.elim0 i, by simpa using h0⟩
  norm_num at h1

/-- Pointwise larger functions preserve `IsContinuousCGF`. -/
theorem IsContinuousCGF.mono_fun {S : Set (ι → ℝ)} {ψ ψ' : (ι → ℝ) → ℝ}
    (hψ : IsContinuousCGF S ψ) (hle : ∀ r, ψ r ≤ ψ' r) : IsContinuousCGF S ψ' :=
  fun k r s hs ↦ (hψ k r s hs).trans <|
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle (r i)) (hs.1 i)

/-- Shrinking the target set $S$ preserves `IsContinuousCGF`. -/
theorem IsContinuousCGF.mono_set {S T : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsContinuousCGF S ψ) (hTS : T ⊆ S) : IsContinuousCGF T ψ :=
  fun k r s hs ↦ hψ k r s ⟨hs.1, hTS hs.2⟩

/-- The set of all continuous cut-generating functions for $S \subseteq \mathbb{R}^\iota$ is
convex. -/
theorem convex_setOf_isContinuousCGF (S : Set (ι → ℝ)) :
    Convex ℝ {ψ : (ι → ℝ) → ℝ | IsContinuousCGF S ψ} := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab k r s hs
  have h1 := hψ₁ k r s hs; have h2 := hψ₂ k r s hs
  have hsum : ∑ i : Fin k, (a • ψ₁ + b • ψ₂) (r i) * s i =
      a * (∑ i : Fin k, ψ₁ (r i) * s i) + b * (∑ i : Fin k, ψ₂ (r i) * s i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]
  rw [hsum]; nlinarith

/-- A CCGF $\psi$ for $S$ is minimal if no CCGF $\psi' \le \psi$ differs from $\psi$. -/
def IsMinimalCCGF (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) : Prop :=
  IsContinuousCGF S ψ ∧ ∀ ψ', IsContinuousCGF S ψ' → (∀ r, ψ' r ≤ ψ r) → ψ' = ψ

theorem isMinimalCCGF_def (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) :
    IsMinimalCCGF S ψ =
      (IsContinuousCGF S ψ ∧
        ∀ ψ', IsContinuousCGF S ψ' → (∀ r, ψ' r ≤ ψ r) → ψ' = ψ) := by rfl

@[grind =] theorem isMinimalCCGF_iff {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsMinimalCCGF S ψ ↔
      IsContinuousCGF S ψ ∧
        ∀ ψ', IsContinuousCGF S ψ' → (∀ r, ψ' r ≤ ψ r) → ψ' = ψ := Iff.rfl

theorem IsMinimalCCGF.isContinuousCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) : IsContinuousCGF S ψ := hψ.1

/-- A CCGF $\psi$ for $S$ is extreme if it is not the midpoint of two distinct CCGFs for $S$. -/
def IsExtremeCCGF (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) : Prop :=
  IsContinuousCGF S ψ ∧
    ∀ ψ₁ ψ₂, IsContinuousCGF S ψ₁ → IsContinuousCGF S ψ₂ →
      (∀ r, ψ r = (ψ₁ r + ψ₂ r) / 2) → ψ₁ = ψ₂

theorem isExtremeCCGF_def (S : Set (ι → ℝ)) (ψ : (ι → ℝ) → ℝ) :
    IsExtremeCCGF S ψ =
      (IsContinuousCGF S ψ ∧
        ∀ ψ₁ ψ₂, IsContinuousCGF S ψ₁ → IsContinuousCGF S ψ₂ →
          (∀ r, ψ r = (ψ₁ r + ψ₂ r) / 2) → ψ₁ = ψ₂) := by rfl

@[grind =] theorem isExtremeCCGF_iff {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsExtremeCCGF S ψ ↔
      IsContinuousCGF S ψ ∧
        ∀ ψ₁ ψ₂, IsContinuousCGF S ψ₁ → IsContinuousCGF S ψ₂ →
          (∀ r, ψ r = (ψ₁ r + ψ₂ r) / 2) → ψ₁ = ψ₂ := Iff.rfl

theorem IsExtremeCCGF.isContinuousCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsExtremeCCGF S ψ) : IsContinuousCGF S ψ := hψ.1

/-- Every extreme CCGF for any set $S \subseteq \mathbb{R}^\iota$ is unconditionally minimal. -/
theorem IsExtremeCCGF.isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsExtremeCCGF S ψ) : IsMinimalCCGF S ψ := by
  refine ⟨hψ.1, fun ψ' hψ' hle ↦ ?_⟩
  let ψ₂ : (ι → ℝ) → ℝ := fun r ↦ 2 * ψ r - ψ' r
  have hψ₂ : IsContinuousCGF S ψ₂ :=
    hψ.1.mono_fun fun r ↦ by dsimp only [ψ₂]; linarith [hle r]
  have heq : ψ' = ψ₂ := hψ.2 ψ' ψ₂ hψ' hψ₂ fun r ↦ by dsimp only [ψ₂]; ring
  funext r; linarith [congrFun heq r]

/-- Extremality of a CCGF is equivalent to membership in `Set.extremePoints` of the convex set
`{φ | IsContinuousCGF S φ}`. -/
theorem isExtremeCCGF_iff_mem_extremePoints {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsExtremeCCGF S ψ ↔
      ψ ∈ ({φ : (ι → ℝ) → ℝ | IsContinuousCGF S φ}).extremePoints ℝ := by
  rw [isExtremeCCGF_iff, mem_extremePoints_iff_left]
  refine ⟨fun ⟨hψ, hext⟩ ↦ ⟨hψ, ?_⟩, fun ⟨hψ, hext⟩ ↦ ⟨hψ, ?_⟩⟩
  · rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hmix⟩
    have hstep : ∀ {φ₁ φ₂ : (ι → ℝ) → ℝ} {t u : ℝ},
        IsContinuousCGF S φ₁ → IsContinuousCGF S φ₂ →
        0 < t → t ≤ u → t + u = 1 → t • φ₁ + u • φ₂ = ψ → φ₁ = φ₂ := by
      intro φ₁ φ₂ t u h₁ h₂ ht htu htu1 hcomb
      let χ : (ι → ℝ) → ℝ := (2 * t) • φ₁ + (1 - 2 * t) • φ₂
      have hχ : IsContinuousCGF S χ :=
        convex_setOf_isContinuousCGF S h₁ h₂ (by linarith) (by linarith) (by ring)
      have h12 : χ = φ₂ := hext χ φ₂ hχ h₂ fun r ↦ by
        have hr := congrFun hcomb r
        simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        have hu : u = 1 - t := by linarith
        rw [hu] at hr; linarith
      funext r; have hr2 := congrFun h12 r
      simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr2; nlinarith
    have h12 : ψ₁ = ψ₂ := (le_total a b).elim (fun hle ↦ hstep hψ₁ hψ₂ ha hle hab hmix)
      fun hle ↦ (hstep hψ₂ hψ₁ hb hle (by linarith) (by rwa [add_comm])).symm
    subst h12; rw [← add_smul, hab, one_smul] at hmix; exact hmix
  · intro ψ₁ ψ₂ hψ₁ hψ₂ hmid
    have hseg : ψ ∈ openSegment ℝ ψ₁ ψ₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun r ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmid r]⟩
    exact (hext ψ₁ hψ₁ ψ₂ hψ₂ hseg).trans
      (hext ψ₂ hψ₂ ψ₁ hψ₁ (by rwa [openSegment_symm])).symm

end ContinuousFeasibleAndCCGF

/-! ### 2. Sublinearity of minimal continuous cut-generating functions -/

section SublinearityOfMinimal

variable {ι : Type*}

private lemma le_of_isMinimalCCGF_update [DecidableEq (ι → ℝ)] {S : Set (ι → ℝ)}
    {ψ : (ι → ℝ) → ℝ} (hψ : IsMinimalCCGF S ψ) (r₀ : ι → ℝ) (v : ℝ)
    (hcgf : IsContinuousCGF S (fun r ↦ if r = r₀ then v else ψ r)) :
    ψ r₀ ≤ v := by
  by_contra hlt; push Not at hlt
  have hle : ∀ r, (if r = r₀ then v else ψ r) ≤ ψ r := fun r ↦ by
    split_ifs with hr; · subst hr; exact hlt.le
    · exact le_rfl
  have hval := congrFun (hψ.2 _ hcgf hle) r₀
  simp only [↓reduceIte] at hval; linarith

/-- Every minimal continuous cut-generating function is subadditive. -/
theorem subadditive_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) : Subadditive ψ := by
  classical
  intro r₁ r₂
  refine le_of_isMinimalCCGF_update hψ (r₁ + r₂) (ψ r₁ + ψ r₂) fun k r s hs ↦ ?_
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ r i = r₁ + r₂
  let t : ℝ := ∑ i ∈ I, s i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hs.1 i
  let r' : Fin (k + 2) → ι → ℝ := Fin.snoc (Fin.snoc r r₁) r₂
  let s' : Fin (k + 2) → ℝ :=
    Fin.snoc (Fin.snoc (fun i ↦ if r i = r₁ + r₂ then 0 else s i) t) t
  have hs'_nn : ∀ j : Fin (k + 2), 0 ≤ s' j :=
    Fin.lastCases (by simpa [s'] using ht) <| Fin.lastCases (by simpa [s'] using ht) fun i ↦ by
      simp only [s', Fin.snoc_castSucc]; split_ifs; · exact le_rfl
      · exact hs.1 i
  have hsum_vec : (∑ j : Fin (k + 2), s' j • r' j) = ∑ i : Fin k, s i • r i := by
    simp only [Fin.sum_univ_castSucc, r', s', Fin.snoc_last, Fin.snoc_castSucc]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i ↦ r i = r₁ + r₂) (fun i ↦ s i • r i)).symm
    have hp1 : ∑ i : Fin k, (if r i = r₁ + r₂ then (0 : ℝ) else s i) • r i =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ r i = r₁ + r₂), s i • r i := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hp2 : ∑ i ∈ I, s i • r i = t • r₁ + t • r₂ :=
      (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans <|
        (Finset.sum_smul ..).symm.trans (smul_add t r₁ r₂)
    rw [hsplit, hp1, hp2]; abel
  have h1 := hψ.1 (k + 2) r' s' ⟨hs'_nn, hsum_vec ▸ hs.2⟩
  have hsum_val : (∑ j : Fin (k + 2), ψ (r' j) * s' j) =
      ∑ i : Fin k, (if r i = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ (r i)) * s i := by
    simp only [Fin.sum_univ_castSucc, r', s', Fin.snoc_last, Fin.snoc_castSucc]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i ↦ r i = r₁ + r₂)
      (fun i ↦ (if r i = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ (r i)) * s i)).symm
    have hp1 : ∑ i : Fin k, ψ (r i) * (if r i = r₁ + r₂ then (0 : ℝ) else s i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ r i = r₁ + r₂),
          (if r i = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ (r i)) * s i := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hp2 : ∑ i ∈ I, (if r i = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ (r i)) * s i =
        ψ r₁ * t + ψ r₂ * t :=
      (Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]).trans <|
        (Finset.mul_sum ..).symm.trans (add_mul _ _ _)
    rw [hsplit, hp1, hp2]; ring
  linarith

/-- Every minimal continuous cut-generating function vanishes at the origin: $\psi(0) = 0$. -/
theorem map_zero_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) : ψ 0 = 0 := by
  classical
  refine le_antisymm ?_ (subadditive_of_isMinimalCCGF hψ).map_zero_nonneg
  refine le_of_isMinimalCCGF_update hψ 0 0 fun k r s hs ↦ ?_
  let s' : Fin k → ℝ := fun i ↦ if r i = 0 then 0 else s i
  have hs'_nn : ∀ i, 0 ≤ s' i := fun i ↦ by
    dsimp only [s']; split_ifs; · exact le_rfl
    · exact hs.1 i
  have hsum_vec : (∑ i : Fin k, s' i • r i) = ∑ i : Fin k, s i • r i :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [s']; split_ifs with hr; · rw [hr, smul_zero, smul_zero]
      · rfl
  have h1 := hψ.1 k r s' ⟨hs'_nn, hsum_vec ▸ hs.2⟩
  have hsum_val : (∑ i : Fin k, ψ (r i) * s' i) =
      ∑ i : Fin k, (if r i = 0 then (0 : ℝ) else ψ (r i)) * s i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [s']; split_ifs <;> simp
  linarith

private lemma map_smul_le_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) {c : ℝ} (hc : 0 < c) (r₀ : ι → ℝ) :
    ψ (c • r₀) ≤ c * ψ r₀ := by
  classical
  refine le_of_isMinimalCCGF_update hψ (c • r₀) (c * ψ r₀) fun k r s hs ↦ ?_
  let r' : Fin k → ι → ℝ := fun i ↦ if r i = c • r₀ then r₀ else r i
  let s' : Fin k → ℝ := fun i ↦ if r i = c • r₀ then c * s i else s i
  have hs'_nn : ∀ i, 0 ≤ s' i := fun i ↦ by
    dsimp only [s']; split_ifs; · exact mul_nonneg hc.le (hs.1 i)
    · exact hs.1 i
  have hsum_vec : (∑ i : Fin k, s' i • r' i) = ∑ i : Fin k, s i • r i :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [r', s']; split_ifs with hr; · rw [hr, smul_smul, mul_comm]
      · rfl
  have h1 := hψ.1 k r' s' ⟨hs'_nn, hsum_vec ▸ hs.2⟩
  have hsum_val : (∑ i : Fin k, ψ (r' i) * s' i) =
      ∑ i : Fin k, (if r i = c • r₀ then c * ψ r₀ else ψ (r i)) * s i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [r', s']; split_ifs; · ring
                                      · rfl
  linarith

/-- Every minimal continuous cut-generating function is positively homogeneous:
$\psi(c \cdot r) = c\,\psi(r)$ for all $c \ge 0$ and $r \in \mathbb{R}^\iota$. -/
theorem map_smul_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) {c : ℝ} (hc : 0 ≤ c) (r : ι → ℝ) :
    ψ (c • r) = c * ψ r := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, zero_mul, map_zero_of_isMinimalCCGF hψ]
  · refine le_antisymm (map_smul_le_of_isMinimalCCGF hψ hc_pos r) ?_
    have hinv := map_smul_le_of_isMinimalCCGF hψ (inv_pos.mpr hc_pos) (c • r)
    rw [inv_smul_smul₀ hc_pos.ne'] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Every minimal continuous cut-generating function is sublinear (`Subadditive.IsSublinear`). -/
theorem isSublinear_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) : Subadditive.IsSublinear ψ :=
  ⟨subadditive_of_isMinimalCCGF hψ, fun _ r hc ↦ map_smul_of_isMinimalCCGF hψ hc r⟩

/-- For any positively homogeneous function $\psi : E \to \mathbb{R}$ on an $\mathbb{R}$-module
$E$, subadditivity is equivalent to convexity on `Set.univ`. -/
theorem subadditive_iff_convexOn_of_posHom {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ψ : E → ℝ} (hhom : ∀ (c : ℝ) (r : E), 0 ≤ c → ψ (c • r) = c * ψ r) :
    Subadditive ψ ↔ ConvexOn ℝ Set.univ ψ := by
  refine ⟨fun hsub ↦ ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, fun hconv x y ↦ ?_⟩
  · calc ψ (a • x + b • y) ≤ ψ (a • x) + ψ (b • y) := hsub (a • x) (b • y)
      _ = a * ψ x + b * ψ y := by rw [hhom a x ha, hhom b y hb]
  · have hmid := hconv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have h2 := hhom 2 ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) zero_le_two
    have hvec : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [hvec] at h2; linarith

/-- Every minimal continuous cut-generating function is convex on all of $\mathbb{R}^\iota$. -/
theorem convexOn_of_isMinimalCCGF {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsMinimalCCGF S ψ) : ConvexOn ℝ Set.univ ψ :=
  (subadditive_iff_convexOn_of_posHom (fun _ r hc ↦ map_smul_of_isMinimalCCGF hψ hc r)).mp
    (subadditive_of_isMinimalCCGF hψ)

end SublinearityOfMinimal

/-! ### 3. $\ell_1$-norm, $\ell_1$-sphere functionals, and Minkowski gauge duality -/

section L1SphereFunctionals

variable {ι : Type*} [Fintype ι]

/-- Coordinate $\ell_1$-norm $\|r\|_1 = \sum_{i \in \iota} |r_i|$ on $\mathbb{R}^\iota$. -/
def l1Norm (r : ι → ℝ) : ℝ := ∑ i, |r i|

theorem l1Norm_def (r : ι → ℝ) : l1Norm r = ∑ i, |r i| := by rfl

@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm_def]

theorem l1Norm_nonneg (r : ι → ℝ) : 0 ≤ l1Norm r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Norm_eq_zero {r : ι → ℝ} : l1Norm r = 0 ↔ r = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]; simp [funext_iff]

@[simp, grind =] theorem l1Norm_neg (r : ι → ℝ) : l1Norm (-r) = l1Norm r := by simp [l1Norm_def]

theorem l1Norm_smul (c : ℝ) (r : ι → ℝ) : l1Norm (c • r) = |c| * l1Norm r := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem l1Norm_add_le (r₁ r₂ : ι → ℝ) : l1Norm (r₁ + r₂) ≤ l1Norm r₁ + l1Norm r₂ := by
  simpa only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i _ ↦ abs_add_le (r₁ i) (r₂ i)

@[simp] theorem l1Norm_single [DecidableEq ι] (i : ι) (c : ℝ) :
    l1Norm (Pi.single i c) = |c| := by
  rw [l1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The supremum norm on $\mathbb{R}^\iota$ is bounded above by the $\ell_1$-norm. -/
theorem norm_le_l1Norm (r : ι → ℝ) : ‖r‖ ≤ l1Norm r :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg r)).mpr fun i ↦ by
    rw [Real.norm_eq_abs, l1Norm_def]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (r j)) (Finset.mem_univ i)

/-- The $\ell_1$-norm on $\mathbb{R}^\iota$ is bounded by $|\iota| \cdot \|r\|_\infty$. -/
theorem l1Norm_le_card_mul_norm (r : ι → ℝ) : l1Norm r ≤ (Fintype.card ι : ℝ) * ‖r‖ := by
  calc l1Norm r = ∑ i : ι, |r i| := rfl
    _ ≤ ∑ _i : ι, ‖r‖ :=
        Finset.sum_le_sum fun i _ ↦ Real.norm_eq_abs (r i) ▸ norm_le_pi_norm r i
    _ = (Fintype.card ι : ℝ) * ‖r‖ := by simp

/-- Continuity of the coordinate $\ell_1$-norm on $\mathbb{R}^\iota$. -/
theorem continuous_l1Norm : Continuous (l1Norm (ι := ι)) := by unfold l1Norm; fun_prop

/-- Hölder $\ell_\infty$/$\ell_1$ inequality: $|a \cdot r| \le \|a\|_\infty \|r\|_1$. -/
theorem abs_dotProduct_le_norm_mul_l1Norm (a r : ι → ℝ) : |a ⬝ᵥ r| ≤ ‖a‖ * l1Norm r := by
  calc |a ⬝ᵥ r| = |∑ i : ι, a i * r i| := rfl
    _ ≤ ∑ i : ι, |a i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |a i| * |r i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ι, ‖a‖ * |r i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Real.norm_eq_abs (a i) ▸ norm_le_pi_norm a i) (abs_nonneg _)
    _ = ‖a‖ * l1Norm r := by rw [← Finset.mul_sum, l1Norm_def]

/-- Dual attainment on the $\ell_1$ unit sphere: for any nonempty finite $\iota$ and
$a \in \mathbb{R}^\iota$, there exists $r$ with $\|r\|_1 = 1$ and $a \cdot r = \|a\|_\infty$. -/
theorem exists_l1Norm_eq_one_dotProduct_eq_norm [Nonempty ι] (a : ι → ℝ) :
    ∃ r : ι → ℝ, l1Norm r = 1 ∧ a ⬝ᵥ r = ‖a‖ := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |a i|) Finset.univ_nonempty
  have hnorm : |a i₀| = ‖a‖ :=
    le_antisymm (Real.norm_eq_abs (a i₀) ▸ norm_le_pi_norm a i₀) <|
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i)
  let sgn : ℝ := if 0 ≤ a i₀ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  refine ⟨sgn • Pi.single i₀ (1 : ℝ), by simp [l1Norm_smul, hsgn_abs], ?_⟩
  rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, ← hnorm]
  dsimp only [sgn]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- The coordinate $\ell_1$ unit sphere $\{r \in \mathbb{R}^\iota \mid \|r\|_1 = 1\}$. -/
def l1Sphere : Set (ι → ℝ) := {r | l1Norm r = 1}

theorem l1Sphere_def : (l1Sphere : Set (ι → ℝ)) = {r | l1Norm r = 1} := by rfl

@[simp, grind =] theorem mem_l1Sphere_iff {r : ι → ℝ} : r ∈ l1Sphere ↔ l1Norm r = 1 := Iff.rfl

theorem neg_mem_l1Sphere {r : ι → ℝ} (hr : r ∈ l1Sphere) : -r ∈ l1Sphere := by
  simpa only [mem_l1Sphere_iff, l1Norm_neg] using hr

/-- The coordinate $\ell_1$ unit sphere is compact in $\mathbb{R}^\iota$. -/
theorem isCompact_l1Sphere : IsCompact (l1Sphere (ι := ι)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_l1Norm continuous_const) <|
    Metric.isBounded_closedBall.subset fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_l1Norm r).trans hr.le

/-- For every nonempty finite index type $\iota$, the $\ell_1$ unit sphere is nonempty. -/
theorem nonempty_l1Sphere [Nonempty ι] : (l1Sphere (ι := ι)).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i₀ (1 : ℝ), by simp [mem_l1Sphere_iff]⟩

private lemma inv_l1Norm_smul_mem_l1Sphere {r : ι → ℝ} (hr : r ≠ 0) :
    (l1Norm r)⁻¹ • r ∈ l1Sphere := by
  have hpos : 0 < l1Norm r := (l1Norm_nonneg r).lt_of_ne' (mt l1Norm_eq_zero.mp hr)
  rw [mem_l1Sphere_iff, l1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- One-sided $\ell_1$-sphere supremum $\sup_{\|r\|_1 = 1} \psi(r)$ on $\mathbb{R}^\iota$. -/
noncomputable def l1SphereSup (ψ : (ι → ℝ) → ℝ) : ℝ := sSup (ψ '' l1Sphere)

theorem l1SphereSup_def (ψ : (ι → ℝ) → ℝ) : l1SphereSup ψ = sSup (ψ '' l1Sphere) := by rfl

theorem le_l1SphereSup_of_mem {ψ : (ι → ℝ) → ℝ} (hbdd : BddAbove (ψ '' l1Sphere))
    {r : ι → ℝ} (hr : r ∈ l1Sphere) : ψ r ≤ l1SphereSup ψ := le_csSup hbdd ⟨r, hr, rfl⟩

theorem l1SphereSup_le_iff [Nonempty ι] {ψ : (ι → ℝ) → ℝ}
    (hbdd : BddAbove (ψ '' l1Sphere)) {M : ℝ} :
    l1SphereSup ψ ≤ M ↔ ∀ r ∈ l1Sphere, ψ r ≤ M := by
  rw [l1SphereSup_def, csSup_le_iff hbdd (nonempty_l1Sphere.image ψ), forall_mem_image]

/-- Linear growth bound $\psi(r) \le \mathrm{l1SphereSup}(\psi)\,\|r\|_1$ for positively
homogeneous functions bounded above on `l1Sphere`. -/
theorem apply_le_l1SphereSup_mul_l1Norm {ψ : (ι → ℝ) → ℝ}
    (hhom : ∀ (c : ℝ) (r : ι → ℝ), 0 ≤ c → ψ (c • r) = c * ψ r)
    (hbdd : BddAbove (ψ '' l1Sphere)) (r : ι → ℝ) :
    ψ r ≤ l1SphereSup ψ * l1Norm r := by
  by_cases hr : r = 0
  · subst hr; have h0 : ψ 0 = 0 := by simpa using hhom 0 0 le_rfl
    rw [h0, l1Norm_zero, mul_zero]
  · have hpos : 0 < l1Norm r := (l1Norm_nonneg r).lt_of_ne' (mt l1Norm_eq_zero.mp hr)
    calc ψ r = ψ (l1Norm r • ((l1Norm r)⁻¹ • r)) := by rw [smul_inv_smul₀ hpos.ne']
      _ = l1Norm r * ψ ((l1Norm r)⁻¹ • r) := hhom _ _ hpos.le
      _ ≤ l1Norm r * l1SphereSup ψ :=
          mul_le_mul_of_nonneg_left
            (le_l1SphereSup_of_mem hbdd (inv_l1Norm_smul_mem_l1Sphere hr)) hpos.le
      _ = l1SphereSup ψ * l1Norm r := mul_comm _ _

/-- Two-sided $\ell_1$-sphere norm $\sup_{\|r\|_1 = 1} |\psi(r)|$ on $\mathbb{R}^\iota$. -/
noncomputable def l1SphereNorm (ψ : (ι → ℝ) → ℝ) : ℝ :=
  sSup ((fun r ↦ |ψ r|) '' l1Sphere)

theorem l1SphereNorm_def (ψ : (ι → ℝ) → ℝ) :
    l1SphereNorm ψ = sSup ((fun r ↦ |ψ r|) '' l1Sphere) := by rfl

theorem abs_le_l1SphereNorm_of_mem {ψ : (ι → ℝ) → ℝ}
    (hbdd : BddAbove ((fun r ↦ |ψ r|) '' l1Sphere)) {r : ι → ℝ} (hr : r ∈ l1Sphere) :
    |ψ r| ≤ l1SphereNorm ψ := le_csSup hbdd ⟨r, hr, rfl⟩

theorem l1SphereNorm_le_iff [Nonempty ι] {ψ : (ι → ℝ) → ℝ}
    (hbdd : BddAbove ((fun r ↦ |ψ r|) '' l1Sphere)) {M : ℝ} :
    l1SphereNorm ψ ≤ M ↔ ∀ r ∈ l1Sphere, |ψ r| ≤ M := by
  rw [l1SphereNorm_def, csSup_le_iff hbdd (nonempty_l1Sphere.image _), forall_mem_image]

theorem l1SphereNorm_nonneg (ψ : (ι → ℝ) → ℝ) : 0 ≤ l1SphereNorm ψ :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

theorem l1SphereNorm_sub_le_of_forall {ψ₁ ψ₂ : (ι → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r ∈ l1Sphere, |ψ₁ r - ψ₂ r| ≤ M) : l1SphereNorm (ψ₁ - ψ₂) ≤ M :=
  Real.sSup_le (forall_mem_image.mpr fun r hr ↦ h r hr) hM

/-- One-sided supremum is bounded above by the two-sided norm on `l1Sphere`. -/
theorem l1SphereSup_le_l1SphereNorm {ψ : (ι → ℝ) → ℝ}
    (hbdd : BddAbove ((fun r ↦ |ψ r|) '' l1Sphere)) : l1SphereSup ψ ≤ l1SphereNorm ψ := by
  rcases (l1Sphere (ι := ι)).eq_empty_or_nonempty with hemp | hne
  · simp [l1SphereSup_def, l1SphereNorm_def, hemp]
  · exact csSup_le (hne.image ψ) <| forall_mem_image.mpr fun r hr ↦
      (le_abs_self (ψ r)).trans (abs_le_l1SphereNorm_of_mem hbdd hr)

/-- Symmetry of the two-sided $\ell_1$-sphere distance. -/
theorem l1SphereNorm_symm (ψ₁ ψ₂ : (ι → ℝ) → ℝ) :
    l1SphereNorm (ψ₁ - ψ₂) = l1SphereNorm (ψ₂ - ψ₁) := by
  rw [l1SphereNorm_def, l1SphereNorm_def]; congr 1; ext y; simp only [Set.mem_image, Pi.sub_apply]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, by rwa [abs_sub_comm]⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r, hr, by rwa [abs_sub_comm]⟩⟩

/-- Two-sided linear growth bound $|\psi(r)| \le \mathrm{l1SphereNorm}(\psi)\,\|r\|_1$ for
positively homogeneous functions bounded on `l1Sphere`. -/
theorem abs_apply_le_l1SphereNorm_mul_l1Norm {ψ : (ι → ℝ) → ℝ}
    (hhom : ∀ (c : ℝ) (r : ι → ℝ), 0 ≤ c → ψ (c • r) = c * ψ r)
    (hbdd : BddAbove ((fun r ↦ |ψ r|) '' l1Sphere)) (r : ι → ℝ) :
    |ψ r| ≤ l1SphereNorm ψ * l1Norm r := by
  by_cases hr : r = 0
  · subst hr; have h0 : ψ 0 = 0 := by simpa using hhom 0 0 le_rfl
    rw [h0, abs_zero, l1Norm_zero, mul_zero]
  · have hpos : 0 < l1Norm r := (l1Norm_nonneg r).lt_of_ne' (mt l1Norm_eq_zero.mp hr)
    calc |ψ r| = |ψ (l1Norm r • ((l1Norm r)⁻¹ • r))| := by rw [smul_inv_smul₀ hpos.ne']
      _ = l1Norm r * |ψ ((l1Norm r)⁻¹ • r)| := by rw [hhom _ _ hpos.le, abs_mul, abs_of_pos hpos]
      _ ≤ l1Norm r * l1SphereNorm ψ :=
          mul_le_mul_of_nonneg_left
            (abs_le_l1SphereNorm_of_mem hbdd (inv_l1Norm_smul_mem_l1Sphere hr)) hpos.le
      _ = l1SphereNorm ψ * l1Norm r := mul_comm _ _

private lemma apply_le_const_mul_l1Norm_of_isSublinear {ψ : (ι → ℝ) → ℝ}
    (hψ : Subadditive.IsSublinear ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ι → ℝ, ψ r ≤ M * l1Norm r := by
  classical
  let w : ι → ℝ := fun i ↦ max 0 (max (ψ (Pi.single i 1)) (ψ (-Pi.single i 1)))
  let M : ℝ := ∑ i : ι, w i
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ le_max_left _ _
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ hw_nn i, fun r ↦ ?_⟩
  have hdecomp : r = ∑ i : ι, r i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum_le : ∀ s : Finset ι, ψ (∑ i ∈ s, r i • Pi.single i (1 : ℝ)) ≤
      ∑ i ∈ s, ψ (r i • Pi.single i (1 : ℝ)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [hψ.map_zero]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (hψ.subadditive _ _).trans (add_le_add le_rfl ih)
  have hterm : ∀ i : ι, ψ (r i • Pi.single i (1 : ℝ)) ≤ M * |r i| := fun i ↦ by
    have hwi : w i ≤ M := Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
    by_cases hri : 0 ≤ r i
    · rw [hψ.map_smul_of_nonneg hri, abs_of_nonneg hri, mul_comm M (r i)]
      exact mul_le_mul_of_nonneg_left (((le_max_left _ _).trans (le_max_right _ _)).trans hwi) hri
    · have hneg : 0 ≤ -r i := by linarith
      have hs : r i • Pi.single i (1 : ℝ) = (-r i) • (-Pi.single i 1) := by
        rw [smul_neg, neg_smul, neg_neg]
      rw [hs, hψ.map_smul_of_nonneg hneg, abs_of_neg (lt_of_not_ge hri), mul_comm M (-r i)]
      exact mul_le_mul_of_nonneg_left
        (((le_max_right _ _).trans (le_max_right _ _)).trans hwi) hneg
  calc ψ r = ψ (∑ i : ι, r i • Pi.single i (1 : ℝ)) := by rw [← hdecomp]
    _ ≤ ∑ i : ι, ψ (r i • Pi.single i (1 : ℝ)) := hsum_le Finset.univ
    _ ≤ ∑ i : ι, M * |r i| := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = M * l1Norm r := by rw [← Finset.mul_sum, l1Norm_def]

/-- Every sublinear functional on $\mathbb{R}^\iota$ (`[Fintype ι]`) has bounded absolute values
on `l1Sphere`. -/
theorem bddAbove_abs_image_l1Sphere_of_isSublinear {ψ : (ι → ℝ) → ℝ}
    (hψ : Subadditive.IsSublinear ψ) : BddAbove ((fun r ↦ |ψ r|) '' l1Sphere) := by
  obtain ⟨M, _, hM⟩ := apply_le_const_mul_l1Norm_of_isSublinear hψ
  refine ⟨M, forall_mem_image.mpr fun r hr ↦ ?_⟩
  have h1 : ψ r ≤ M := by simpa only [mem_l1Sphere_iff.mp hr, mul_one] using hM r
  have hadd : 0 ≤ ψ r + ψ (-r) := by
    have := hψ.subadditive r (-r); rwa [add_neg_cancel, hψ.map_zero] at this
  have hneg : ψ (-r) ≤ M := by
    simpa only [l1Norm_neg, mem_l1Sphere_iff.mp hr, mul_one] using hM (-r)
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- On $\mathbb{R}^\iota$ (`[Fintype ι]`), `l1SphereSup` and `l1SphereNorm` coincide for every
sublinear functional. -/
theorem l1SphereSup_eq_l1SphereNorm_of_isSublinear {ψ : (ι → ℝ) → ℝ}
    (hψ : Subadditive.IsSublinear ψ) : l1SphereSup ψ = l1SphereNorm ψ := by
  have hbdd_abs := bddAbove_abs_image_l1Sphere_of_isSublinear hψ
  refine le_antisymm (l1SphereSup_le_l1SphereNorm hbdd_abs) ?_
  rcases (l1Sphere (ι := ι)).eq_empty_or_nonempty with hemp | hne
  · simp [l1SphereSup_def, l1SphereNorm_def, hemp]
  · obtain ⟨M, hM⟩ := hbdd_abs
    have hbdd : BddAbove (ψ '' l1Sphere) :=
      ⟨M, forall_mem_image.mpr fun r hr ↦ (le_abs_self (ψ r)).trans (hM ⟨r, hr, rfl⟩)⟩
    refine csSup_le (hne.image _) (forall_mem_image.mpr fun r hr ↦ ?_)
    have h1 := le_l1SphereSup_of_mem hbdd hr
    have hneg := le_l1SphereSup_of_mem hbdd (neg_mem_l1Sphere hr)
    have hadd : 0 ≤ ψ r + ψ (-r) := by
      have := hψ.subadditive r (-r); rwa [add_neg_cancel, hψ.map_zero] at this
    exact abs_le.mpr ⟨by linarith, h1⟩

end L1SphereFunctionals

section GaugeBridge

/-- Every sublinear functional on $\mathbb{R}^\iota$ (`[Finite ι]`) is continuous. -/
theorem continuous_of_isSublinear {ι : Type*} [Finite ι] {ψ : (ι → ℝ) → ℝ}
    (hψ : Subadditive.IsSublinear ψ) : Continuous ψ := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM_nn, hM⟩ := apply_le_const_mul_l1Norm_of_isSublinear hψ
  let L : ℝ≥0 := ⟨M * (Fintype.card ι : ℝ), by positivity⟩
  have hlip : LipschitzWith L ψ := lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
    rw [Real.norm_eq_abs]
    have hdir : ∀ u v : ι → ℝ, ψ u - ψ v ≤ (L : ℝ) * ‖u - v‖ := fun u v ↦ by
      calc ψ u - ψ v ≤ ψ (u - v) := hψ.subadditive.sub_le u v
        _ ≤ M * l1Norm (u - v) := hM (u - v)
        _ ≤ M * ((Fintype.card ι : ℝ) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (l1Norm_le_card_mul_norm (u - v)) hM_nn
        _ = (L : ℝ) * ‖u - v‖ := by
            rw [show (L : ℝ) = M * (Fintype.card ι : ℝ) from rfl]; ring
    exact abs_sub_le_iff.mpr ⟨hdir x y, by simpa [norm_sub_rev] using hdir y x⟩
  exact hlip.continuous

/-- For a nonnegative sublinear functional $\psi : \mathbb{R}^\iota \to \mathbb{R}$
(`[Finite ι]`), its unit sublevel set $K = \{x \mid \psi(x) \le 1\}$ is closed and convex,
contains $0$ in its interior, and satisfies $\mathrm{gauge}\,K = \psi$. -/
theorem gauge_sublevel_eq_of_isSublinear_nonneg {ι : Type*} [Finite ι] {ψ : (ι → ℝ) → ℝ}
    (hψ : Subadditive.IsSublinear ψ) (hnn : ∀ x, 0 ≤ ψ x) :
    IsClosed {x : ι → ℝ | ψ x ≤ 1} ∧
      Convex ℝ {x : ι → ℝ | ψ x ≤ 1} ∧
      (0 : ι → ℝ) ∈ interior {x : ι → ℝ | ψ x ≤ 1} ∧
      gauge {x : ι → ℝ | ψ x ≤ 1} = ψ := by
  have hcont : Continuous ψ := continuous_of_isSublinear hψ
  have hconvOn : ConvexOn ℝ Set.univ ψ :=
    (subadditive_iff_convexOn_of_posHom hψ.2).mp hψ.subadditive
  refine ⟨isClosed_le hcont continuous_const, by simpa using hconvOn.convex_le 1, ?_, ?_⟩
  · refine interior_maximal (Set.ofPred_subset_ofPred.mpr fun _ hx ↦ hx.le)
      (isOpen_lt hcont continuous_const) ?_
    change ψ 0 < 1; rw [hψ.map_zero]; exact zero_lt_one
  · funext x; rw [gauge_def']
    have hset : {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • x ∈ {y : ι → ℝ | ψ y ≤ 1}} =
        {r : ℝ | 0 < r ∧ ψ x ≤ r} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact and_congr_right fun hr ↦ by
        rw [hψ.map_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
    rw [hset]
    have hne : {r : ℝ | 0 < r ∧ ψ x ≤ r}.Nonempty :=
      ⟨ψ x + 1, by linarith [hnn x], by linarith⟩
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ ψ x ≤ r} := ⟨ψ x, fun _ hr ↦ hr.2⟩
    refine le_antisymm ?_ (le_csInf hne fun _ hr ↦ hr.2)
    exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le hbdd ⟨by linarith [hnn x], by linarith⟩

/-- For any convex set $K \subseteq \mathbb{R}^\iota$ with $0 \in \mathrm{int}(K)$ and any
$S \subseteq \mathbb{R}^\iota$, `gauge K` is a CCGF for $S$ iff $\mathrm{int}(K)$ and $S$ are
disjoint. -/
theorem isContinuousCGF_gauge_iff {ι : Type*} {K S : Set (ι → ℝ)}
    (hconv : Convex ℝ K) (h0 : (0 : ι → ℝ) ∈ interior K) :
    IsContinuousCGF S (gauge K) ↔ Disjoint (interior K) S := by
  have hnhds : K ∈ 𝓝 (0 : ι → ℝ) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ K := absorbent_nhds_zero hnhds
  refine ⟨fun hcgf ↦ Set.disjoint_left.mpr fun x hxK hxS ↦ ?_, fun hdisj k r s hs ↦ ?_⟩
  · linarith [hcgf.one_le_of_mem hxS, (gauge_lt_one_iff_mem_interior hconv hnhds).mpr hxK]
  · have hge : 1 ≤ gauge K (∑ i : Fin k, s i • r i) := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_right.mp hdisj hs.2 ((gauge_lt_one_iff_mem_interior hconv hnhds).mp hlt)
    refine hge.trans <| (gauge_sum_le hconv habs Finset.univ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gauge_smul_of_nonneg (hs.1 i), smul_eq_mul, mul_comm]

end GaugeBridge

/-! ### 4. Cut inequalities, extreme cuts, and cut facets -/

section ExtremeCutInequalities

variable {k : ℕ}

/-- A vector $c \in \mathbb{R}^k$ defines a valid cut inequality $c \cdot s \ge 1$ on
$P \subseteq \mathbb{R}^k$. -/
def IsCutIneq (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) : Prop :=
  ∀ s ∈ P, 1 ≤ dotProduct c s

theorem isCutIneq_def (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) :
    IsCutIneq P c = ∀ s ∈ P, 1 ≤ dotProduct c s := by rfl

@[grind =] theorem isCutIneq_iff {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsCutIneq P c ↔ ∀ s ∈ P, 1 ≤ dotProduct c s := Iff.rfl

/-- Validity of a cut inequality $c \cdot s \ge 1$ is invariant under taking `convexHull`. -/
theorem isCutIneq_convexHull_iff {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsCutIneq (convexHull ℝ P) c ↔ IsCutIneq P c := by
  refine ⟨fun h s hs ↦ h s (subset_convexHull ℝ P hs), fun h s hs ↦ ?_⟩
  have hconv : Convex ℝ {x : Fin k → ℝ | 1 ≤ dotProduct c x} := by
    intro x hx y hy a b ha hb hab
    have hx' : 1 ≤ c ⬝ᵥ x := hx; have hy' : 1 ≤ c ⬝ᵥ y := hy
    change 1 ≤ c ⬝ᵥ (a • x + b • y)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; nlinarith
  exact convexHull_min h hconv hs

/-- A cut inequality $c \cdot s \ge 1$ on $P \subseteq \mathbb{R}^k$ is extreme if it is valid
and cannot be written as the midpoint of two distinct valid cut inequalities on $P$. -/
def IsExtremeCutIneq (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) : Prop :=
  IsCutIneq P c ∧
    ∀ c₁ c₂, IsCutIneq P c₁ → IsCutIneq P c₂ →
      (∀ i, c i = (c₁ i + c₂ i) / 2) → c₁ = c₂

theorem isExtremeCutIneq_def (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) :
    IsExtremeCutIneq P c =
      (IsCutIneq P c ∧
        ∀ c₁ c₂, IsCutIneq P c₁ → IsCutIneq P c₂ →
          (∀ i, c i = (c₁ i + c₂ i) / 2) → c₁ = c₂) := by rfl

@[grind =] theorem isExtremeCutIneq_iff {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsExtremeCutIneq P c ↔
      IsCutIneq P c ∧
        ∀ c₁ c₂, IsCutIneq P c₁ → IsCutIneq P c₂ →
          (∀ i, c i = (c₁ i + c₂ i) / 2) → c₁ = c₂ := Iff.rfl

theorem IsExtremeCutIneq.isCutIneq {P : Set (Fin k → ℝ)} {c : Fin k → ℝ}
    (hc : IsExtremeCutIneq P c) : IsCutIneq P c := hc.1

/-- Extremality of a cut inequality is invariant under taking `convexHull`. -/
theorem isExtremeCutIneq_convexHull_iff {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsExtremeCutIneq (convexHull ℝ P) c ↔ IsExtremeCutIneq P c := by
  simp only [isExtremeCutIneq_iff, isCutIneq_convexHull_iff]

/-- A cut inequality $c \cdot s \ge 1$ on $P \subseteq \mathbb{R}^k$ defines a cut facet if it is
valid on $P$ and attains equality at $k$ linearly independent points of $P$. -/
def IsCutFacet (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) : Prop :=
  IsCutIneq P c ∧
    ∃ s : Fin k → Fin k → ℝ,
      (∀ j, s j ∈ P ∧ dotProduct c (s j) = 1) ∧ LinearIndependent ℝ s

theorem isCutFacet_def (P : Set (Fin k → ℝ)) (c : Fin k → ℝ) :
    IsCutFacet P c =
      (IsCutIneq P c ∧
        ∃ s : Fin k → Fin k → ℝ,
          (∀ j, s j ∈ P ∧ dotProduct c (s j) = 1) ∧ LinearIndependent ℝ s) := by rfl

@[grind =] theorem isCutFacet_iff {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} :
    IsCutFacet P c ↔
      IsCutIneq P c ∧
        ∃ s : Fin k → Fin k → ℝ,
          (∀ j, s j ∈ P ∧ dotProduct c (s j) = 1) ∧ LinearIndependent ℝ s := Iff.rfl

theorem IsCutFacet.isCutIneq {P : Set (Fin k → ℝ)} {c : Fin k → ℝ} (hc : IsCutFacet P c) :
    IsCutIneq P c := hc.1

/-- For any family of vectors on the affine hyperplane $\{x \mid c \cdot x = 1\}$, linear
independence is equivalent to affine independence. -/
theorem linearIndependent_iff_affineIndependent_of_dotProduct_eq_one {ι κ : Type*} [Fintype κ]
    {c : κ → ℝ} {s : ι → κ → ℝ} (hs : ∀ j, dotProduct c (s j) = 1) :
    LinearIndependent ℝ s ↔ AffineIndependent ℝ s := by
  refine ⟨fun hlin ↦ affineIndependent_iff.mpr fun t w _ hcomb ↦
      linearIndependent_iff'.mp hlin t w hcomb,
    fun haff ↦ linearIndependent_iff'.mpr fun t w hcomb ↦ ?_⟩
  have hw : ∑ j ∈ t, w j = 0 := by
    have hdot : c ⬝ᵥ (∑ j ∈ t, w j • s j) = 0 := by rw [hcomb, dotProduct_zero]
    rw [dotProduct_sum] at hdot
    simpa only [dotProduct_smul, smul_eq_mul, hs, mul_one] using hdot
  exact affineIndependent_iff.mp haff t w hw hcomb

/-- Every cut facet on $P \subseteq \mathbb{R}^k$ is an extreme cut inequality on $P$. -/
theorem IsCutFacet.isExtremeCutIneq {P : Set (Fin k → ℝ)} {c : Fin k → ℝ}
    (hf : IsCutFacet P c) : IsExtremeCutIneq P c := by
  rcases hf with ⟨hc, s, hs, hlin⟩
  refine ⟨hc, fun c₁ c₂ hc₁ hc₂ hmid ↦ ?_⟩
  have hdiff : ∀ j : Fin k, (c₁ - c₂) ⬝ᵥ s j = 0 := fun j ↦ by
    have h1 := hc₁ (s j) (hs j).1; have h2 := hc₂ (s j) (hs j).1
    have hceq : c = (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂ := funext fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmid i]
    have havg : c ⬝ᵥ s j = (c₁ ⬝ᵥ s j + c₂ ⬝ᵥ s j) / 2 := by
      rw [hceq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [sub_dotProduct]; linarith [(hs j).2]
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (c₁ - c₂) ⬝ᵥ v
      map_add' := dotProduct_add (c₁ - c₂)
      map_smul' := fun a v ↦ by simp [dotProduct_smul] }
  have hker : Submodule.span ℝ (Set.range s) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hdiff j)
  funext i; have : Nonempty (Fin k) := ⟨i⟩
  have hspan : Submodule.span ℝ (Set.range s) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by simp)
  have h0 : (c₁ - c₂) ⬝ᵥ Pi.single i (1 : ℝ) = 0 := hker (hspan.symm ▸ Submodule.mem_top)
  rwa [dotProduct_single, mul_one, Pi.sub_apply, sub_eq_zero] at h0

/-- A cut facet for $P$ remains a cut facet for $\mathrm{conv}(P)$. -/
theorem isCutFacet_convexHull_of_isCutFacet {P : Set (Fin k → ℝ)} {c : Fin k → ℝ}
    (hf : IsCutFacet P c) : IsCutFacet (convexHull ℝ P) c := by
  rcases hf with ⟨hc, s, hs, hlin⟩
  exact ⟨isCutIneq_convexHull_iff.mpr hc, s,
    fun j ↦ ⟨subset_convexHull ℝ P (hs j).1, (hs j).2⟩, hlin⟩

end ExtremeCutInequalities

/-! ### 5. Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section SeparationWitnesses

private lemma isContinuousCGF_abs_coord {S : Set (Fin 2 → ℝ)} (j : Fin 2)
    (hS : ∀ x ∈ S, 1 ≤ |x j|) : IsContinuousCGF S (fun r ↦ |r j|) := fun k r s hs ↦ by
  have hj : 1 ≤ |∑ i : Fin k, s i * r i j| := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hS _ hs.2
  calc (1 : ℝ) ≤ |∑ i : Fin k, s i * r i j| := hj
    _ ≤ ∑ i : Fin k, |s i * r i j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin k, |r i j| * s i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hs.1 i), mul_comm]

/-- Positive witness on $\mathbb{R}^2$: for $S = \{x \mid |x_0| \ge 1\}$, $\psi(r) = |r_0|$ is an
extreme (hence minimal and valid) CCGF. -/
theorem exists_isExtremeCCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ), IsExtremeCCGF S ψ := by
  let S : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 1 ≤ |x 0|}
  let ψ : (Fin 2 → ℝ) → ℝ := fun r ↦ |r 0|
  refine ⟨S, ψ, isContinuousCGF_abs_coord 0 fun _ hx ↦ hx, fun ψ₁ ψ₂ h₁ h₂ hmid ↦ ?_⟩
  have hge_nz : ∀ (φ : (Fin 2 → ℝ) → ℝ), IsContinuousCGF S φ →
      ∀ r : Fin 2 → ℝ, r 0 ≠ 0 → |r 0| ≤ φ r := fun φ hφ r hr0 ↦ by
    have ha : 0 < |r 0| := abs_pos.mpr hr0
    have hval : 1 ≤ φ r * |r 0|⁻¹ := by
      simpa using hφ 1 (fun _ ↦ r) (fun _ ↦ |r 0|⁻¹)
        ⟨fun _ ↦ inv_nonneg.mpr ha.le, by
          change 1 ≤ |(∑ _ : Fin 1, |r 0|⁻¹ • r) 0|; simp [abs_mul, inv_mul_cancel₀ ha.ne']⟩
    have hmul := mul_le_mul_of_nonneg_right hval ha.le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at hmul
  have he1 : ψ₁ ![1, 0] = 1 ∧ ψ₂ ![1, 0] = 1 := by
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ S := by simp [S]
    have hm : (1 : ℝ) = (ψ₁ ![1, 0] + ψ₂ ![1, 0]) / 2 := by simpa [ψ] using hmid ![1, 0]
    exact ⟨by linarith [h₁.one_le_of_mem hmem, h₂.one_le_of_mem hmem],
      by linarith [h₁.one_le_of_mem hmem, h₂.one_le_of_mem hmem]⟩
  funext r
  by_cases hr0 : r 0 = 0
  · have hge0 : ∀ (φ : (Fin 2 → ℝ) → ℝ),
        IsContinuousCGF S φ → φ ![1, 0] = 1 → 0 ≤ φ r := fun φ hφ hφ1 ↦ by
      have hval := hφ 2 ![r, ![1, 0]] ![1, 1]
        ⟨fun i ↦ by fin_cases i <;> norm_num, by
          change 1 ≤ |(∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i •
            (![r, ![1, 0]] : Fin 2 → Fin 2 → ℝ) i) 0|; simp [Fin.sum_univ_two, hr0]⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hφ1] at hval
      linarith
    have hm := hmid r; simp only [ψ, hr0, abs_zero] at hm
    linarith [hge0 ψ₁ h₁ he1.1, hge0 ψ₂ h₂ he1.2]
  · linarith [hge_nz ψ₁ h₁ r hr0, hge_nz ψ₂ h₂ r hr0, hmid r]

/-- Positive witness on $\mathbb{R}^2$ for `IsMinimalCCGF`. -/
theorem exists_isMinimalCCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ), IsMinimalCCGF S ψ :=
  let ⟨S, ψ, hψ⟩ := exists_isExtremeCCGF_fin2; ⟨S, ψ, hψ.isMinimalCCGF⟩

/-- Positive witness on $\mathbb{R}^2$ for `IsContinuousCGF`. -/
theorem exists_isContinuousCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ), IsContinuousCGF S ψ :=
  let ⟨S, ψ, hψ⟩ := exists_isExtremeCCGF_fin2; ⟨S, ψ, hψ.isContinuousCGF⟩

/-- Negative witness on $\mathbb{R}^2$ for `IsContinuousCGF`. -/
theorem exists_not_isContinuousCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ), ¬ IsContinuousCGF S ψ := by
  refine ⟨{x : Fin 2 → ℝ | 1 ≤ |x 0|}, 0, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (0 : (Fin 2 → ℝ) → ℝ) ![1, 0] := h.one_le_of_mem (by simp)
  norm_num at h1

/-- Separation witness on $\mathbb{R}^2$: a valid CCGF that is not minimal. -/
theorem exists_isContinuousCGF_not_isMinimalCCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ),
      IsContinuousCGF S ψ ∧ ¬ IsMinimalCCGF S ψ := by
  obtain ⟨S, ψ, hψ⟩ := exists_isContinuousCGF_fin2
  refine ⟨S, fun r ↦ ψ r + 1, hψ.mono_fun fun r ↦ by linarith, fun hmin ↦ ?_⟩
  linarith [congrFun (hmin.2 ψ hψ fun r ↦ by linarith) 0]

/-- Separation witness on $\mathbb{R}^2$: for $S = \{(\pm 1, \pm 1)\}$,
$\psi(r) = (|r_0| + |r_1|)/2$ is a minimal CCGF that is not extreme. -/
theorem exists_isMinimalCCGF_not_isExtremeCCGF_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → ℝ),
      IsMinimalCCGF S ψ ∧ ¬ IsExtremeCCGF S ψ := by
  let S : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | |x 0| = 1 ∧ |x 1| = 1}
  let ψ₁ : (Fin 2 → ℝ) → ℝ := fun r ↦ |r 0|
  let ψ₂ : (Fin 2 → ℝ) → ℝ := fun r ↦ |r 1|
  let ψ : (Fin 2 → ℝ) → ℝ := fun r ↦ (|r 0| + |r 1|) / 2
  have hψ₁ : IsContinuousCGF S ψ₁ := isContinuousCGF_abs_coord 0 fun _ hx ↦ hx.1.ge
  have hψ₂ : IsContinuousCGF S ψ₂ := isContinuousCGF_abs_coord 1 fun _ hx ↦ hx.2.ge
  have hψ : IsContinuousCGF S ψ := by
    have hmid : (1 / 2 : ℝ) • ψ₁ + (1 / 2 : ℝ) • ψ₂ = ψ := funext fun r ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ψ, ψ₁, ψ₂]; ring
    exact hmid ▸ convex_setOf_isContinuousCGF S hψ₁ hψ₂ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, ψ, ⟨hψ, fun φ hφ hle ↦ ?_⟩, fun hext ↦ ?_⟩
  · funext r; refine le_antisymm (hle r) ?_
    let sgn : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
    have hsgn_abs : ∀ x : ℝ, |sgn x| = 1 := fun x ↦ by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul : ∀ x : ℝ, sgn x * |x| = x := fun x ↦ by
      dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
    let M : ℝ := max |r 0| |r 1| + 1
    have hM_pos : 0 < M := by positivity
    have hM0 : 0 ≤ M - |r 0| := by dsimp only [M]; linarith [le_max_left |r 0| |r 1|]
    have hM1 : 0 ≤ M - |r 1| := by dsimp only [M]; linarith [le_max_right |r 0| |r 1|]
    let rays : Fin 3 → Fin 2 → ℝ := fun i ↦
      match i with | 0 => r | 1 => ![2 * sgn (r 0), 0] | 2 => ![0, 2 * sgn (r 1)]
    let w : Fin 3 → ℝ := fun i ↦
      match i with | 0 => 1 / M | 1 => (M - |r 0|) / (2 * M) | 2 => (M - |r 1|) / (2 * M)
    have hval := hφ 3 rays w ⟨fun i ↦ by fin_cases i <;> dsimp only [w] <;> positivity, by
      change |(∑ i : Fin 3, w i • rays i) 0| = 1 ∧ |(∑ i : Fin 3, w i • rays i) 1| = 1
      have hc0 : (∑ i : Fin 3, w i • rays i) 0 = sgn (r 0) := by
        simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, rays,
          Matrix.cons_val_zero, mul_zero, add_zero]
        field_simp [hM_pos.ne']; linear_combination -(hsgn_mul (r 0))
      have hc1 : (∑ i : Fin 3, w i • rays i) 1 = sgn (r 1) := by
        simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, rays,
          Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
        field_simp [hM_pos.ne']; linear_combination -(hsgn_mul (r 1))
      exact ⟨by rw [hc0, hsgn_abs], by rw [hc1, hsgn_abs]⟩⟩
    simp only [Fin.sum_univ_three, rays, w] at hval
    have hφa : φ ![2 * sgn (r 0), 0] ≤ 1 := by
      have := hle ![2 * sgn (r 0), 0]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), hsgn_abs, abs_zero] at this; linarith
    have hφb : φ ![0, 2 * sgn (r 1)] ≤ 1 := by
      have := hle ![0, 2 * sgn (r 1)]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), hsgn_abs, abs_zero] at this; linarith
    have hbound :
        1 ≤ φ r * (1 / M) + 1 * ((M - |r 0|) / (2 * M)) + 1 * ((M - |r 1|) / (2 * M)) := by
      linarith [mul_le_mul_of_nonneg_right hφa (show 0 ≤ (M - |r 0|) / (2 * M) by positivity),
        mul_le_mul_of_nonneg_right hφb (show 0 ≤ (M - |r 1|) / (2 * M) by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hbound hM_pos.le
    have hlhs : M * (φ r * (1 / M) + 1 * ((M - |r 0|) / (2 * M)) +
        1 * ((M - |r 1|) / (2 * M))) = φ r + M - (|r 0| + |r 1|) / 2 := by
      field_simp [hM_pos.ne']; ring
    rw [hlhs, mul_one] at hmul; dsimp only [ψ]; linarith
  · have h10 := congrFun (hext.2 ψ₁ ψ₂ hψ₁ hψ₂ fun _ ↦ rfl) ![1, 0]; simp [ψ₁, ψ₂] at h10

/-- Positive witness on $\mathbb{R}^2$ for `IsCutFacet` (hence `IsExtremeCutIneq` and
`IsCutIneq`). -/
theorem exists_isCutFacet_fin2 :
    ∃ (P : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ), IsCutFacet P c := by
  let P : Set (Fin 2 → ℝ) := {Pi.single 0 1, Pi.single 1 1}
  let c : Fin 2 → ℝ := ![1, 1]
  have hvalid : IsCutIneq P c := by
    rintro s (rfl | rfl) <;> simp [c, dotProduct_single]
  refine ⟨P, c, hvalid, Pi.basisFun ℝ (Fin 2), fun j ↦ ?_,
    (Pi.basisFun ℝ (Fin 2)).linearIndependent⟩
  fin_cases j
  · simp [P, c, dotProduct_single]
  · simp [P, c, dotProduct_single]

/-- Positive witness on $\mathbb{R}^2$ for `IsExtremeCutIneq`. -/
theorem exists_isExtremeCutIneq_fin2 :
    ∃ (P : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ), IsExtremeCutIneq P c :=
  let ⟨P, c, hf⟩ := exists_isCutFacet_fin2; ⟨P, c, hf.isExtremeCutIneq⟩

/-- Negative witness on $\mathbb{R}^2$ for `IsCutIneq`. -/
theorem exists_not_isCutIneq_fin2 :
    ∃ (P : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ), ¬ IsCutIneq P c := by
  refine ⟨{![1, 0], ![0, 1]}, ![0, 0], fun h ↦ ?_⟩
  have h1 := h ![1, 0] (Set.mem_insert _ _)
  simp [dotProduct, Fin.sum_univ_two] at h1; norm_num at h1

/-- Separation witness on $\mathbb{R}^2$: a valid cut inequality that is not extreme. -/
theorem exists_isCutIneq_not_isExtremeCutIneq_fin2 :
    ∃ (P : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ),
      IsCutIneq P c ∧ ¬ IsExtremeCutIneq P c := by
  let P : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
  have hval : ∀ t : ℝ, 1 ≤ t → IsCutIneq P ![t, t] := fun t ht s hs ↦ by
    rcases hs with rfl | rfl <;> simp [dotProduct, Fin.sum_univ_two, ht]
  refine ⟨P, ![2, 2], hval 2 (by norm_num), fun hext ↦ ?_⟩
  have heq : (![1, 1] : Fin 2 → ℝ) = ![3, 3] :=
    hext.2 ![1, 1] ![3, 3] (hval 1 le_rfl) (hval 3 (by norm_num)) fun i ↦ by
      fin_cases i <;> norm_num
  have h0 := congrFun heq 0; norm_num at h0

end SeparationWitnesses

end PaperLib.Optimization.CutGenerating
