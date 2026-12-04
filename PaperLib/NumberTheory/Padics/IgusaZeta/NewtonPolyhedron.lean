module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.WellQuasiOrder

/-!
# Local Newton Polyhedra, Dickson's Lemma, Faces, and Normal Cones

Convex-geometric and combinatorial theory of local Newton polyhedra
$\Gamma(S) \subseteq \mathbb{R}_{\ge 0}^n$ for arbitrary exponent sets $S \subseteq \mathbb{N}^n$
(modeled as `Set (Fin n →₀ ℕ)`): orthants and coordinate duality, Dickson's finite generation
theorem, Minkowski-sum decomposition, topological closedness, degree-cutoff stabilization, real and
integer support minima, exposed faces, compactness and finiteness of faces, strict integer valuation
gaps, and the normal-cone partition of $\mathbb{R}_{\ge 0}^n$. All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.NewtonPolyhedron.nonnegOrthant`, `PaperLib.NewtonPolyhedron.posOrthant`,
  `PaperLib.NewtonPolyhedron.natVecToReal`, `PaperLib.NewtonPolyhedron.finsuppToReal`,
  `PaperLib.NewtonPolyhedron.orthantDot`, `PaperLib.NewtonPolyhedron.orthantDotCLM`,
  `PaperLib.NewtonPolyhedron.multiIndexWeight`: orthants, embeddings, and coordinate pairings.
- `PaperLib.NewtonPolyhedron.orthantUnion`, `PaperLib.NewtonPolyhedron.newtonPolyhedron`:
  translated orthant union and local Newton polyhedron $\Gamma(S)$.
- `PaperLib.NewtonPolyhedron.supportMin`, `PaperLib.NewtonPolyhedron.natSupportMin`: real and
  integer support minima.
- `PaperLib.NewtonPolyhedron.firstMeetLocus`,
  `PaperLib.NewtonPolyhedron.IsFaceOfNewtonPolyhedron`,
  `PaperLib.NewtonPolyhedron.IsProperFaceOfNewtonPolyhedron`,
  `PaperLib.NewtonPolyhedron.associatedCone`, `PaperLib.NewtonPolyhedron.firstMeetSetoid`: exposed
  faces, first-meet loci, and dual normal cones.

## Main results

- `PaperLib.NewtonPolyhedron.exists_finset_orthantUnion_eq`,
  `PaperLib.NewtonPolyhedron.newtonPolyhedron_eq_convexHull_add_nonnegOrthant`,
  `PaperLib.NewtonPolyhedron.isClosed_newtonPolyhedron`,
  `PaperLib.NewtonPolyhedron.exists_forall_ge_newtonPolyhedron_trunc_eq`: Dickson's finite
  generation, Minkowski-sum decomposition, closedness, and degree-cutoff stabilization.
- `PaperLib.NewtonPolyhedron.exists_mem_support_orthantDot_eq_supportMin`,
  `PaperLib.NewtonPolyhedron.coe_natSupportMin`,
  `PaperLib.NewtonPolyhedron.exists_mem_natSupportMin_eq`: attainment and integrality of support
  minima.
- `PaperLib.NewtonPolyhedron.isFaceOfNewtonPolyhedron_iff_exists_firstMeetLocus`,
  `PaperLib.NewtonPolyhedron.isProperFace_firstMeetLocus_iff`,
  `PaperLib.NewtonPolyhedron.isCompact_firstMeetLocus_iff`,
  `PaperLib.NewtonPolyhedron.finite_isFaceOfNewtonPolyhedron`,
  `PaperLib.NewtonPolyhedron.nonnegOrthant_eq_zero_union_biUnion_properFaces`,
  `PaperLib.NewtonPolyhedron.existsUnique_face_mem_associatedCone`: exposed face characterization,
  compactness, finiteness, and normal-cone partition.

## References

- A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. **32** (1976),
  1–31, `doi:10.1007/bf01389769`.
- J. Denef and K. Hoornaert, *Newton polyhedra and Igusa's local zeta function*, J. Number Theory
  **89** (2001), 31–64, `doi:10.1006/jnth.2000.2606`.
- J. Denef, *On the degree of Igusa's local zeta function*, Amer. J. Math. **109** (1987),
  991–1008, `doi:10.2307/2374583`.
- J.-I. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced
  Mathematics **14**, AMS, 2000/2007, `doi:10.1090/amsip/014`.

## Tags

Newton polyhedron, Dickson lemma, exposed face, normal cone, Igusa local zeta function
-/

public section

open Set
open scoped Pointwise

namespace PaperLib.NewtonPolyhedron

/-! ### Orthants, Coordinate Embeddings, and Canonical Duality -/

/-- The closed nonnegative orthant $\mathbb{R}_{\ge 0}^n = \{v \in \mathbb{R}^n \mid \forall i,\,
0 \le v_i\}$. -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, 0 ≤ v i}

/-- Explicit set-builder formula for `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {v | ∀ i, 0 ≤ v i} := by rfl

@[grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {v : Fin n → ℝ} : v ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ v i :=
  Iff.rfl

/-- The origin belongs to the nonnegative orthant $\mathbb{R}_{\ge 0}^n$. -/
theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegOrthant n := fun _ ↦ le_rfl

/-- The nonnegative orthant $\mathbb{R}_{\ge 0}^n$ is closed under vector addition. -/
theorem add_mem_nonnegOrthant {n : ℕ} {u v : Fin n → ℝ}
    (hu : u ∈ nonnegOrthant n) (hv : v ∈ nonnegOrthant n) : u + v ∈ nonnegOrthant n :=
  fun i ↦ add_nonneg (hu i) (hv i)

/-- The nonnegative orthant $\mathbb{R}_{\ge 0}^n$ is closed under nonnegative scalar
multiplication. -/
theorem smul_mem_nonnegOrthant {n : ℕ} {c : ℝ} {v : Fin n → ℝ}
    (hc : 0 ≤ c) (hv : v ∈ nonnegOrthant n) : c • v ∈ nonnegOrthant n :=
  fun i ↦ mul_nonneg hc (hv i)

/-- The nonnegative orthant $\mathbb{R}_{\ge 0}^n$ is convex over $\mathbb{R}$. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_nonnegOrthant (smul_mem_nonnegOrthant ha hx) (smul_mem_nonnegOrthant hb hy)

/-- The nonnegative orthant $\mathbb{R}_{\ge 0}^n$ is topologically closed in $\mathbb{R}^n$. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {v : Fin n → ℝ | 0 ≤ v i} := by
    ext v; simp [mem_nonnegOrthant_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- The strictly positive orthant $\mathbb{R}_{> 0}^n = \{v \in \mathbb{R}^n \mid \forall i,\,
0 < v_i\}$. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, 0 < v i}

/-- Explicit set-builder formula for `posOrthant`. -/
theorem posOrthant_def (n : ℕ) : posOrthant n = {v | ∀ i, 0 < v i} := by rfl

@[grind =]
theorem mem_posOrthant_iff {n : ℕ} {v : Fin n → ℝ} : v ∈ posOrthant n ↔ ∀ i, 0 < v i := Iff.rfl

/-- Every vector in the strictly positive orthant lies in the nonnegative orthant. -/
theorem posOrthant_subset_nonnegOrthant (n : ℕ) : posOrthant n ⊆ nonnegOrthant n :=
  fun _ hv i ↦ (hv i).le

/-- Coordinatewise cast from integer multi-indices `Fin n → ℕ` into `Fin n → ℝ`. -/
def natVecToReal {n : ℕ} (k : Fin n → ℕ) : Fin n → ℝ := fun i ↦ (k i : ℝ)

/-- Explicit coordinatewise formula for `natVecToReal`. -/
theorem natVecToReal_def {n : ℕ} (k : Fin n → ℕ) : natVecToReal k = fun i ↦ (k i : ℝ) := by rfl

@[simp, grind =]
theorem natVecToReal_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    natVecToReal k i = (k i : ℝ) := by rfl

@[simp]
theorem natVecToReal_zero {n : ℕ} : natVecToReal (0 : Fin n → ℕ) = 0 := by ext i; simp

/-- Every natural multi-index embeds into the nonnegative orthant. -/
theorem natVecToReal_mem_nonnegOrthant {n : ℕ} (k : Fin n → ℕ) :
    natVecToReal k ∈ nonnegOrthant n := fun i ↦ Nat.cast_nonneg (k i)

/-- The embedding `natVecToReal` is injective. -/
theorem natVecToReal_injective {n : ℕ} : Function.Injective (@natVecToReal n) :=
  fun _ _ h ↦ funext fun i ↦ Nat.cast_injective (congr_fun h i)

@[simp]
theorem natVecToReal_inj {n : ℕ} {k₁ k₂ : Fin n → ℕ} :
    natVecToReal k₁ = natVecToReal k₂ ↔ k₁ = k₂ := natVecToReal_injective.eq_iff

/-- Coordinatewise cast from finitely supported exponent tuples `Fin n →₀ ℕ` into `Fin n → ℝ`. -/
def finsuppToReal {n : ℕ} (ω : Fin n →₀ ℕ) : Fin n → ℝ := fun i ↦ (ω i : ℝ)

/-- Explicit coordinatewise formula for `finsuppToReal`. -/
theorem finsuppToReal_def {n : ℕ} (ω : Fin n →₀ ℕ) : finsuppToReal ω = fun i ↦ (ω i : ℝ) := by rfl

@[simp, grind =]
theorem finsuppToReal_apply {n : ℕ} (ω : Fin n →₀ ℕ) (i : Fin n) :
    finsuppToReal ω i = (ω i : ℝ) := by rfl

@[simp]
theorem finsuppToReal_zero {n : ℕ} : finsuppToReal (0 : Fin n →₀ ℕ) = 0 := by ext i; simp

/-- Every finitely supported natural exponent tuple embeds into the nonnegative orthant. -/
theorem finsuppToReal_mem_nonnegOrthant {n : ℕ} (ω : Fin n →₀ ℕ) :
    finsuppToReal ω ∈ nonnegOrthant n := fun i ↦ Nat.cast_nonneg (ω i)

/-- The embedding `finsuppToReal` is injective. -/
theorem finsuppToReal_injective {n : ℕ} : Function.Injective (@finsuppToReal n) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congr_fun h i)

@[simp]
theorem finsuppToReal_inj {n : ℕ} {ω₁ ω₂ : Fin n →₀ ℕ} :
    finsuppToReal ω₁ = finsuppToReal ω₂ ↔ ω₁ = ω₂ := finsuppToReal_injective.eq_iff

/-- Standard coordinate bilinear dot product $a \cdot y = \sum_{i=1}^n a_i y_i$ on
$\mathbb{R}^n$. -/
def orthantDot {n : ℕ} (a y : Fin n → ℝ) : ℝ := ∑ i, a i * y i

/-- Explicit sum formula for `orthantDot`. -/
theorem orthantDot_def {n : ℕ} (a y : Fin n → ℝ) : orthantDot a y = ∑ i, a i * y i := by rfl

@[simp]
theorem orthantDot_zero_left {n : ℕ} (y : Fin n → ℝ) : orthantDot 0 y = 0 := by simp [orthantDot]

@[simp]
theorem orthantDot_zero_right {n : ℕ} (a : Fin n → ℝ) : orthantDot a 0 = 0 := by simp [orthantDot]

@[simp]
theorem orthantDot_add_left {n : ℕ} (a b y : Fin n → ℝ) :
    orthantDot (a + b) y = orthantDot a y + orthantDot b y := by
  simp [orthantDot, add_mul, Finset.sum_add_distrib]

@[simp]
theorem orthantDot_add_right {n : ℕ} (a y z : Fin n → ℝ) :
    orthantDot a (y + z) = orthantDot a y + orthantDot a z := by
  simp [orthantDot, mul_add, Finset.sum_add_distrib]

@[simp]
theorem orthantDot_neg_left {n : ℕ} (a y : Fin n → ℝ) :
    orthantDot (-a) y = -orthantDot a y := by simp [orthantDot, Finset.sum_neg_distrib]

@[simp]
theorem orthantDot_neg_right {n : ℕ} (a y : Fin n → ℝ) :
    orthantDot a (-y) = -orthantDot a y := by simp [orthantDot, Finset.sum_neg_distrib]

@[simp]
theorem orthantDot_smul_left {n : ℕ} (c : ℝ) (a y : Fin n → ℝ) :
    orthantDot (c • a) y = c * orthantDot a y := by simp [orthantDot, mul_assoc, Finset.mul_sum]

@[simp]
theorem orthantDot_smul_right {n : ℕ} (c : ℝ) (a y : Fin n → ℝ) :
    orthantDot a (c • y) = c * orthantDot a y := by
  simp only [orthantDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The coordinate pairing `orthantDot` is symmetric. -/
theorem orthantDot_comm {n : ℕ} (a y : Fin n → ℝ) : orthantDot a y = orthantDot y a := by
  simp only [orthantDot, mul_comm]

/-- On the nonnegative orthant, `orthantDot` is nonnegative. -/
theorem orthantDot_nonneg {n : ℕ} {a y : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) : 0 ≤ orthantDot a y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hy i)

@[simp]
theorem orthantDot_natVecToReal_finsuppToReal {n : ℕ} (k : Fin n → ℕ) (ω : Fin n →₀ ℕ) :
    orthantDot (natVecToReal k) (finsuppToReal ω) = ((∑ i, k i * ω i : ℕ) : ℝ) := by
  simp [orthantDot]

/-- The continuous linear functional $y \mapsto a \cdot y$ in `StrongDual ℝ (Fin n → ℝ)`. -/
def orthantDotCLM {n : ℕ} (a : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) where
  toFun := orthantDot a
  map_add' := orthantDot_add_right a
  map_smul' c y := by simp
  cont := by unfold orthantDot; fun_prop

@[simp, grind =]
theorem orthantDotCLM_apply {n : ℕ} (a y : Fin n → ℝ) : orthantDotCLM a y = orthantDot a y := by rfl

/-- Every continuous linear functional on `Fin n → ℝ` is represented by `orthantDotCLM a` for some
vector `a : Fin n → ℝ`. -/
theorem exists_orthantDotCLM_eq {n : ℕ} (l : StrongDual ℝ (Fin n → ℝ)) :
    ∃ a : Fin n → ℝ, l = orthantDotCLM a := by
  refine ⟨fun i ↦ l (Pi.single i 1), ?_⟩
  ext y
  have hy : (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) = y := by ext j; simp [Pi.single_apply]
  calc
    l y = l (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) := by rw [hy]
    _ = ∑ i : Fin n, y i * l (Pi.single i 1) := by simp [map_sum, map_smul]
    _ = ∑ i : Fin n, l (Pi.single i 1) * y i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = orthantDotCLM (fun i ↦ l (Pi.single i 1)) y := by simp [orthantDot]

/-- Total weight $\sigma(k) = \sum_{i=1}^n k_i$ of a multi-index $k \in \mathbb{N}^n$. -/
def multiIndexWeight {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ i, k i

/-- Explicit sum formula for `multiIndexWeight`. -/
theorem multiIndexWeight_def {n : ℕ} (k : Fin n → ℕ) : multiIndexWeight k = ∑ i, k i := by rfl

@[simp]
theorem multiIndexWeight_zero {n : ℕ} : multiIndexWeight (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexWeight]

/-! ### Dickson's Lemma and Local Newton Polyhedra -/

/-- The union of translated nonnegative orthants $\bigcup_{\omega \in S} (\omega +
\mathbb{R}_{\ge 0}^n)$ associated to an exponent set $S \subseteq \mathbb{N}^n$. -/
def orthantUnion {n : ℕ} (S : Set (Fin n →₀ ℕ)) : Set (Fin n → ℝ) :=
  ⋃ ω ∈ S, ({finsuppToReal ω} + nonnegOrthant n)

/-- Explicit indexed-union formula for `orthantUnion`. -/
theorem orthantUnion_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    orthantUnion S = ⋃ ω ∈ S, ({finsuppToReal ω} + nonnegOrthant n) := by rfl

@[grind =]
theorem mem_orthantUnion_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} {y : Fin n → ℝ} :
    y ∈ orthantUnion S ↔ ∃ ω ∈ S, ∀ i, (ω i : ℝ) ≤ y i := by
  simp only [orthantUnion, mem_iUnion, mem_add, mem_singleton_iff, exists_eq_left,
    mem_nonnegOrthant_iff]
  refine ⟨fun ⟨ω, hω, v, hv, hy⟩ ↦ ⟨ω, hω, fun i ↦ hy ▸ le_add_of_nonneg_right (hv i)⟩,
    fun ⟨ω, hω, hle⟩ ↦ ⟨ω, hω, y - finsuppToReal ω, fun i ↦ sub_nonneg.mpr (hle i), ?_⟩⟩
  ext i; simp

/-- `orthantUnion` is monotone with respect to inclusion of exponent sets. -/
theorem orthantUnion_mono {n : ℕ} {S T : Set (Fin n →₀ ℕ)} (hST : S ⊆ T) :
    orthantUnion S ⊆ orthantUnion T := fun _ hy ↦
  let ⟨ω, hω, hle⟩ := mem_orthantUnion_iff.mp hy; mem_orthantUnion_iff.mpr ⟨ω, hST hω, hle⟩

private theorem exists_minimal_le_of_mem {n : ℕ} {S : Set (Fin n →₀ ℕ)} {ω : Fin n →₀ ℕ}
    (hω : ω ∈ S) :
    ∃ ω₀ ∈ S, (∀ i, ω₀ i ≤ ω i) ∧ ∀ ω' ∈ S, (∀ i, ω' i ≤ ω₀ i) → ω' = ω₀ := by
  obtain ⟨ω₀, ⟨hω₀S, hω₀le⟩, hmin⟩ :=
    WellFounded.has_min (InvImage.wf (fun x : Fin n →₀ ℕ ↦ ∑ i, x i) wellFounded_lt)
      {ω' ∈ S | ∀ i, ω' i ≤ ω i} ⟨ω, hω, fun _ ↦ le_rfl⟩
  refine ⟨ω₀, hω₀S, hω₀le, fun ω' hω'S hle' ↦ Finsupp.ext fun i ↦ ?_⟩
  have hsum_ge : ∑ j, ω₀ j ≤ ∑ j, ω' j :=
    not_lt.mp (hmin ω' ⟨hω'S, fun j ↦ (hle' j).trans (hω₀le j)⟩)
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle' j).mp
    (le_antisymm (Finset.sum_le_sum fun j _ ↦ hle' j) hsum_ge)) i (Finset.mem_univ i)

/-- **Dickson's finite generation theorem** for translated orthants: for any subset
$S \subseteq \mathbb{N}^n$, there exists a finite subset $F \subseteq S$ generating the exact same
union of translated nonnegative orthants. -/
theorem exists_finset_orthantUnion_eq {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    ∃ F : Finset (Fin n →₀ ℕ),
      (F : Set (Fin n →₀ ℕ)) ⊆ S ∧ orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ)) := by
  let r : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop := fun ω₁ ω₂ ↦ ∀ i, ω₁ i ≤ ω₂ i
  have hr_wqo : WellQuasiOrdered r := fun f ↦ wellQuasiOrdered_le (fun m i ↦ f m i)
  let M : Set (Fin n →₀ ℕ) := {ω ∈ S | ∀ ω' ∈ S, (∀ i, ω' i ≤ ω i) → ω' = ω}
  have hM_anti : IsAntichain r M := fun ω₁ hω₁ ω₂ hω₂ hne hle ↦ hne (hω₂.2 ω₁ hω₁.1 hle)
  have hM_fin : M.Finite := hM_anti.finite_of_wellQuasiOrdered hr_wqo
  refine ⟨hM_fin.toFinset, fun ω hω ↦ (hM_fin.mem_toFinset.mp hω).1,
    Subset.antisymm (fun y hy ↦ ?_) (orthantUnion_mono fun ω hω ↦ (hM_fin.mem_toFinset.mp hω).1)⟩
  obtain ⟨ω, hωS, hωy⟩ := mem_orthantUnion_iff.mp hy
  obtain ⟨ω₀, hω₀S, hω₀le, hω₀min⟩ := exists_minimal_le_of_mem hωS
  exact mem_orthantUnion_iff.mpr ⟨ω₀, hM_fin.mem_toFinset.mpr ⟨hω₀S, hω₀min⟩,
    fun i ↦ (Nat.cast_le.mpr (hω₀le i)).trans (hωy i)⟩

/-- Any finite subset $F$ whose `orthantUnion` equals that of a nonempty set $S$ is itself
nonempty. -/
theorem finset_nonempty_of_orthantUnion_eq {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {F : Finset (Fin n →₀ ℕ)} (hF : orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ))) :
    F.Nonempty := by
  obtain ⟨ω, hω⟩ := hS
  obtain ⟨ω', hω', -⟩ := mem_orthantUnion_iff.mp
    (hF ▸ mem_orthantUnion_iff.mpr ⟨ω, hω, fun _ ↦ le_rfl⟩)
  exact ⟨ω', hω'⟩

/-- Nonempty form of Dickson's finite generation theorem: when $S$ is nonempty, there is a
nonempty finite subset $F \subseteq S$ with the same `orthantUnion`. -/
theorem exists_finset_nonempty_orthantUnion_eq {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty) :
    ∃ F : Finset (Fin n →₀ ℕ),
      F.Nonempty ∧ (F : Set (Fin n →₀ ℕ)) ⊆ S ∧
        orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ)) :=
  let ⟨F, hFS, hF⟩ := exists_finset_orthantUnion_eq S
  ⟨F, finset_nonempty_of_orthantUnion_eq hS hF, hFS, hF⟩

/-- The local Newton polyhedron $\Gamma(S) = \mathrm{conv}\bigl(\bigcup_{\omega \in S} (\omega +
\mathbb{R}_{\ge 0}^n)\bigr) \subseteq \mathbb{R}_{\ge 0}^n$ of an exponent set
$S \subseteq \mathbb{N}^n$. -/
def newtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (orthantUnion S)

/-- Explicit convex-hull formula for `newtonPolyhedron`. -/
theorem newtonPolyhedron_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    newtonPolyhedron S = convexHull ℝ (orthantUnion S) := by rfl

@[simp]
theorem newtonPolyhedron_empty {n : ℕ} : newtonPolyhedron (∅ : Set (Fin n →₀ ℕ)) = ∅ := by
  simp [newtonPolyhedron, orthantUnion]

@[simp]
theorem newtonPolyhedron_nonempty_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} :
    (newtonPolyhedron S).Nonempty ↔ S.Nonempty := by
  rw [newtonPolyhedron, convexHull_nonempty_iff]
  exact ⟨fun ⟨_, hy⟩ ↦ let ⟨ω, hω, _⟩ := mem_orthantUnion_iff.mp hy; ⟨ω, hω⟩,
    fun ⟨ω, hω⟩ ↦ ⟨finsuppToReal ω, mem_orthantUnion_iff.mpr ⟨ω, hω, fun _ ↦ le_rfl⟩⟩⟩

/-- Every exponent vector $\omega \in S$ embeds into `newtonPolyhedron S`. -/
theorem finsuppToReal_mem_newtonPolyhedron {n : ℕ} {S : Set (Fin n →₀ ℕ)} {ω : Fin n →₀ ℕ}
    (hω : ω ∈ S) : finsuppToReal ω ∈ newtonPolyhedron S :=
  subset_convexHull ℝ _ (mem_orthantUnion_iff.mpr ⟨ω, hω, fun _ ↦ le_rfl⟩)

/-- The local Newton polyhedron $\Gamma(S)$ is convex. -/
theorem convex_newtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) : Convex ℝ (newtonPolyhedron S) :=
  convex_convexHull ℝ (orthantUnion S)

/-- The local Newton polyhedron $\Gamma(S)$ is contained in the nonnegative orthant
$\mathbb{R}_{\ge 0}^n$. -/
theorem newtonPolyhedron_subset_nonnegOrthant {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    newtonPolyhedron S ⊆ nonnegOrthant n :=
  convexHull_min (fun _ hy ↦ let ⟨ω, _, hle⟩ := mem_orthantUnion_iff.mp hy
    fun i ↦ (Nat.cast_nonneg (ω i)).trans (hle i)) (convex_nonnegOrthant n)

/-- The local Newton polyhedron $\Gamma(S)$ is invariant under translation by vectors in the
nonnegative orthant $\mathbb{R}_{\ge 0}^n$. -/
theorem add_mem_newtonPolyhedron {n : ℕ} {S : Set (Fin n →₀ ℕ)} {y v : Fin n → ℝ}
    (hy : y ∈ newtonPolyhedron S) (hv : v ∈ nonnegOrthant n) : y + v ∈ newtonPolyhedron S := by
  suffices hsub : newtonPolyhedron S ⊆ {z : Fin n → ℝ | z + v ∈ newtonPolyhedron S} from hsub hy
  refine convexHull_min (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_)
  · obtain ⟨ω, hω, hle⟩ := mem_orthantUnion_iff.mp hz
    exact subset_convexHull ℝ _ (mem_orthantUnion_iff.mpr ⟨ω, hω, fun i ↦
      (hle i).trans (le_add_of_nonneg_right (hv i))⟩)
  · have hcomb : (a • z₁ + b • z₂) + v = a • (z₁ + v) + b • (z₂ + v) := by
      calc
        (a • z₁ + b • z₂) + v = (a • z₁ + b • z₂) + (a + b) • v := by rw [hab, one_smul]
        _ = a • (z₁ + v) + b • (z₂ + v) := by rw [add_smul, smul_add, smul_add]; abel
    rw [mem_ofPred_eq, hcomb]
    exact (convex_newtonPolyhedron S) hz₁ hz₂ ha hb hab

/-- For any exponent set $S \subseteq \mathbb{N}^n$, $\Gamma(S)$ decomposes as the Minkowski sum
$\mathrm{conv}(\iota(S)) + \mathbb{R}_{\ge 0}^n$. -/
theorem newtonPolyhedron_eq_convexHull_image_add_nonnegOrthant {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    newtonPolyhedron S = convexHull ℝ (finsuppToReal '' S) + nonnegOrthant n := by
  refine Subset.antisymm
    (convexHull_min (fun y hy ↦ ?_) ((convex_convexHull ℝ _).add (convex_nonnegOrthant n))) ?_
  · obtain ⟨ω, hω, hle⟩ := mem_orthantUnion_iff.mp hy
    refine ⟨finsuppToReal ω, subset_convexHull ℝ _ (mem_image_of_mem _ hω),
      y - finsuppToReal ω, fun i ↦ sub_nonneg.mpr (hle i), ?_⟩
    ext i; simp
  · rintro _ ⟨x, hx, v, hv, rfl⟩
    refine add_mem_newtonPolyhedron (convexHull_min ?_ (convex_newtonPolyhedron S) hx) hv
    rintro _ ⟨ω, hω, rfl⟩
    exact finsuppToReal_mem_newtonPolyhedron hω

/-- **Minkowski-sum decomposition** of the local Newton polyhedron: if a finite subset
$F \subseteq \mathbb{N}^n$ generates the same translated-orthant union as $S$, then
$\Gamma(S) = \mathrm{conv}(\iota(F)) + \mathbb{R}_{\ge 0}^n$. -/
theorem newtonPolyhedron_eq_convexHull_add_nonnegOrthant {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    {F : Finset (Fin n →₀ ℕ)} (hF : orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ))) :
    newtonPolyhedron S =
      convexHull ℝ (finsuppToReal '' (F : Set (Fin n →₀ ℕ))) + nonnegOrthant n := by
  rw [newtonPolyhedron, hF, ← newtonPolyhedron_def,
    newtonPolyhedron_eq_convexHull_image_add_nonnegOrthant]

/-- The local Newton polyhedron $\Gamma(S)$ is topologically closed in $\mathbb{R}^n$ for every
exponent set $S \subseteq \mathbb{N}^n$. -/
theorem isClosed_newtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    IsClosed (newtonPolyhedron S) := by
  obtain ⟨F, -, hF⟩ := exists_finset_orthantUnion_eq S
  rw [newtonPolyhedron_eq_convexHull_add_nonnegOrthant hF]
  exact (isClosed_nonnegOrthant n).add_left_of_isCompact
    ((F.finite_toSet.image finsuppToReal).isCompact_convexHull ℝ)

/-- **Degree-cutoff stabilization**: for every exponent set $S \subseteq \mathbb{N}^n$, there exists
a degree bound $N_1 \in \mathbb{N}$ such that for all $D \ge N_1$, truncating $S$ to total degree
at most $D$ yields the exact same Newton polyhedron $\Gamma(S)$. -/
theorem exists_forall_ge_newtonPolyhedron_trunc_eq {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    ∃ N₁ : ℕ, ∀ D ≥ N₁, newtonPolyhedron {ω ∈ S | (∑ i, ω i) ≤ D} = newtonPolyhedron S := by
  obtain ⟨F, hFS, hF⟩ := exists_finset_orthantUnion_eq S
  refine ⟨F.sup fun ω ↦ ∑ i, ω i, fun D hD ↦ ?_⟩
  have hsub₁ : (F : Set (Fin n →₀ ℕ)) ⊆ {ω ∈ S | (∑ i, ω i) ≤ D} := fun ω hω ↦
    ⟨hFS hω, (Finset.le_sup (f := fun x : Fin n →₀ ℕ ↦ ∑ i, x i) hω).trans hD⟩
  have hu : orthantUnion {ω ∈ S | (∑ i, ω i) ≤ D} = orthantUnion S :=
    Subset.antisymm (orthantUnion_mono fun _ h ↦ h.1) (hF.trans_subset (orthantUnion_mono hsub₁))
  simp [newtonPolyhedron, hu]

/-! ### Support Minimum and Integer Specialization -/

/-- Support minimum $m(a) = \inf_{y \in \Gamma(S)} (a \cdot y)$ of a covector $a \in \mathbb{R}^n$
over the local Newton polyhedron $\Gamma(S)$. -/
noncomputable def supportMin {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) : ℝ :=
  sInf (orthantDot a '' newtonPolyhedron S)

/-- Explicit infimum formula for `supportMin`. -/
theorem supportMin_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) :
    supportMin S a = sInf (orthantDot a '' newtonPolyhedron S) := by rfl

/-- For any $a \in \mathbb{R}_{\ge 0}^n$, the image of $\Gamma(S)$ under `orthantDot a` is bounded
below (by $0$). -/
theorem bddBelow_image_orthantDot {n : ℕ} {S : Set (Fin n →₀ ℕ)} {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) : BddBelow (orthantDot a '' newtonPolyhedron S) := by
  refine ⟨0, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  exact orthantDot_nonneg ha (newtonPolyhedron_subset_nonnegOrthant S hy)

/-- For nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the support minimum `supportMin S a` is
nonnegative. -/
theorem supportMin_nonneg {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty) {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) : 0 ≤ supportMin S a := by
  refine le_csInf ((newtonPolyhedron_nonempty_iff.mpr hS).image _) ?_; rintro _ ⟨y, hy, rfl⟩
  exact orthantDot_nonneg ha (newtonPolyhedron_subset_nonnegOrthant S hy)

/-- Every point $y \in \Gamma(S)$ satisfies $m(a) \le a \cdot y$ when $a \in
\mathbb{R}_{\ge 0}^n$. -/
theorem supportMin_le_of_mem {n : ℕ} {S : Set (Fin n →₀ ℕ)} {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) {y : Fin n → ℝ} (hy : y ∈ newtonPolyhedron S) :
    supportMin S a ≤ orthantDot a y :=
  csInf_le (bddBelow_image_orthantDot ha) (mem_image_of_mem _ hy)

private theorem exists_mem_finset_orthantDot_eq_supportMin {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {F : Finset (Fin n →₀ ℕ)} (hFS : (F : Set (Fin n →₀ ℕ)) ⊆ S)
    (hF : orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ)))
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    ∃ ω ∈ F, orthantDot a (finsuppToReal ω) = supportMin S a := by
  obtain ⟨ω₀, hω₀F, hω₀min⟩ := F.exists_min_image (fun ω ↦ orthantDot a (finsuppToReal ω))
    (finset_nonempty_of_orthantUnion_eq hS hF)
  refine ⟨ω₀, hω₀F, le_antisymm (le_csInf ((newtonPolyhedron_nonempty_iff.mpr hS).image _) ?_)
    (supportMin_le_of_mem ha (finsuppToReal_mem_newtonPolyhedron (hFS hω₀F)))⟩
  rintro _ ⟨y, hy, rfl⟩
  suffices hsub : newtonPolyhedron S ⊆
      {z : Fin n → ℝ | orthantDot a (finsuppToReal ω₀) ≤ orthantDot a z} from hsub hy
  rw [newtonPolyhedron, hF]
  refine convexHull_min (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hc₁₂ ↦ ?_)
  · obtain ⟨ω, hωF, hle⟩ := mem_orthantUnion_iff.mp hz
    exact (hω₀min ω hωF).trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (ha i))
  · rw [mem_ofPred_eq, orthantDot_add_right, orthantDot_smul_right, orthantDot_smul_right]
    calc
      orthantDot a (finsuppToReal ω₀) =
          c₁ * orthantDot a (finsuppToReal ω₀) + c₂ * orthantDot a (finsuppToReal ω₀) := by
        rw [← add_mul, hc₁₂, one_mul]
      _ ≤ c₁ * orthantDot a z₁ + c₂ * orthantDot a z₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ hc₁) (mul_le_mul_of_nonneg_left hz₂ hc₂)

/-- For nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the infimum `supportMin S a` over
$\Gamma(S)$ is attained at an integer exponent vector $\omega \in S$. -/
theorem exists_mem_support_orthantDot_eq_supportMin {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    ∃ ω ∈ S, orthantDot a (finsuppToReal ω) = supportMin S a :=
  let ⟨_, hFS, hF⟩ := exists_finset_orthantUnion_eq S
  let ⟨ω, hωF, heq⟩ := exists_mem_finset_orthantDot_eq_supportMin hS hFS hF ha
  ⟨ω, hFS hωF, heq⟩

/-- At $a = 0$, the support minimum on any nonempty Newton polyhedron vanishes. -/
@[simp]
theorem supportMin_zero {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty) : supportMin S 0 = 0 := by
  obtain ⟨ω, -, heq⟩ := exists_mem_support_orthantDot_eq_supportMin hS (zero_mem_nonnegOrthant n)
  simpa using heq.symm

/-- Integer support minimum $m_{\mathbb{N}}(k) = \inf_{\omega \in S} \sum_{i=1}^n k_i \omega_i$
for $k \in \mathbb{N}^n$. -/
noncomputable def natSupportMin {n : ℕ} (S : Set (Fin n →₀ ℕ)) (k : Fin n → ℕ) : ℕ :=
  sInf ((fun ω : Fin n →₀ ℕ ↦ ∑ i, k i * ω i) '' S)

/-- Explicit infimum formula for `natSupportMin`. -/
theorem natSupportMin_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (k : Fin n → ℕ) :
    natSupportMin S k = sInf ((fun ω : Fin n →₀ ℕ ↦ ∑ i, k i * ω i) '' S) := by rfl

/-- Every exponent $\omega \in S$ satisfies `natSupportMin S k ≤ ∑ i, k i * ω i`. -/
theorem natSupportMin_le {n : ℕ} {S : Set (Fin n →₀ ℕ)} {ω : Fin n →₀ ℕ} (hω : ω ∈ S)
    (k : Fin n → ℕ) : natSupportMin S k ≤ ∑ i, k i * ω i :=
  Nat.sInf_le (mem_image_of_mem _ hω)

/-- For nonempty $S$ and $k \in \mathbb{N}^n$, `natSupportMin S k` is attained at some
$\omega \in S$. -/
theorem exists_mem_natSupportMin_eq {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    (k : Fin n → ℕ) : ∃ ω ∈ S, ∑ i, k i * ω i = natSupportMin S k :=
  (mem_image _ _ _).mp (Nat.sInf_mem (hS.image (fun ω : Fin n →₀ ℕ ↦ ∑ i, k i * ω i)))

/-- For nonempty $S$ and $k \in \mathbb{N}^n$, the natural support minimum `natSupportMin S k`
coincides after casting to $\mathbb{R}$ with `supportMin S (natVecToReal k)`. -/
theorem coe_natSupportMin {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty) (k : Fin n → ℕ) :
    (natSupportMin S k : ℝ) = supportMin S (natVecToReal k) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hωS, heq⟩ :=
      exists_mem_support_orthantDot_eq_supportMin hS (natVecToReal_mem_nonnegOrthant k)
    exact (Nat.cast_le.mpr (natSupportMin_le hωS k)).trans_eq
      ((orthantDot_natVecToReal_finsuppToReal k ω).symm.trans heq)
  · obtain ⟨ω, hωS, heq⟩ := exists_mem_natSupportMin_eq hS k
    exact (supportMin_le_of_mem (natVecToReal_mem_nonnegOrthant k)
      (finsuppToReal_mem_newtonPolyhedron hωS)).trans_eq
      ((orthantDot_natVecToReal_finsuppToReal k ω).trans (congrArg Nat.cast heq))

/-! ### First Meet Locus, Faces, Compactness, Finiteness, and Normal-Cone Partition -/

/-- The first meet locus $F(a) = \{z \in \Gamma(S) \mid a \cdot z = m(a)\}$ of a covector
$a \in \mathbb{R}^n$ with the Newton polyhedron $\Gamma(S)$. -/
def firstMeetLocus {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z ∈ newtonPolyhedron S | orthantDot a z = supportMin S a}

/-- Explicit set-builder formula for `firstMeetLocus`. -/
theorem firstMeetLocus_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) :
    firstMeetLocus S a = {z ∈ newtonPolyhedron S | orthantDot a z = supportMin S a} := by rfl

@[simp, grind =]
theorem mem_firstMeetLocus_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} {a z : Fin n → ℝ} :
    z ∈ firstMeetLocus S a ↔ z ∈ newtonPolyhedron S ∧ orthantDot a z = supportMin S a := Iff.rfl

/-- A subset $\tau \subseteq \mathbb{R}^n$ is a face of the local Newton polyhedron $\Gamma(S)$ if
it is nonempty and exposed in $\Gamma(S)$ over $\mathbb{R}$. -/
def IsFaceOfNewtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) : Prop :=
  τ.Nonempty ∧ IsExposed ℝ (newtonPolyhedron S) τ

/-- Explicit propositional formula for `IsFaceOfNewtonPolyhedron`. -/
theorem isFaceOfNewtonPolyhedron_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) :
    IsFaceOfNewtonPolyhedron S τ = (τ.Nonempty ∧ IsExposed ℝ (newtonPolyhedron S) τ) := by rfl

@[simp, grind =]
theorem isFaceOfNewtonPolyhedron_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} {τ : Set (Fin n → ℝ)} :
    IsFaceOfNewtonPolyhedron S τ ↔ τ.Nonempty ∧ IsExposed ℝ (newtonPolyhedron S) τ := Iff.rfl

/-- Every face of $\Gamma(S)$ is contained in $\Gamma(S)$. -/
theorem IsFaceOfNewtonPolyhedron.subset {n : ℕ} {S : Set (Fin n →₀ ℕ)} {τ : Set (Fin n → ℝ)}
    (hτ : IsFaceOfNewtonPolyhedron S τ) : τ ⊆ newtonPolyhedron S := hτ.2.subset

/-- A subset $\tau \subseteq \mathbb{R}^n$ is a proper face of $\Gamma(S)$ if it is a face and
$\tau \neq \Gamma(S)$. -/
def IsProperFaceOfNewtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) : Prop :=
  IsFaceOfNewtonPolyhedron S τ ∧ τ ≠ newtonPolyhedron S

/-- Explicit propositional formula for `IsProperFaceOfNewtonPolyhedron`. -/
theorem isProperFaceOfNewtonPolyhedron_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) :
    IsProperFaceOfNewtonPolyhedron S τ =
      (IsFaceOfNewtonPolyhedron S τ ∧ τ ≠ newtonPolyhedron S) := by rfl

@[simp, grind =]
theorem isProperFaceOfNewtonPolyhedron_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} {τ : Set (Fin n → ℝ)} :
    IsProperFaceOfNewtonPolyhedron S τ ↔
      IsFaceOfNewtonPolyhedron S τ ∧ τ ≠ newtonPolyhedron S := Iff.rfl

private theorem single_one_mem_nonnegOrthant {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ nonnegOrthant n := fun j ↦ by
  by_cases hji : j = i; · subst hji; simp
  · simp [hji]

private theorem orthantDot_single_one {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    orthantDot a (Pi.single i (1 : ℝ)) = a i := by simp [orthantDot, Pi.single_apply]

private theorem firstMeetLocus_eq_toExposed {n : ℕ} (S : Set (Fin n →₀ ℕ)) {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) :
    firstMeetLocus S a = (-orthantDotCLM a).toExposed (newtonPolyhedron S) := by
  ext z
  simp only [mem_firstMeetLocus_iff, ContinuousLinearMap.toExposed, mem_ofPred_eq,
    neg_apply, orthantDotCLM_apply, neg_le_neg_iff]
  refine and_congr_right fun hz ↦ ⟨fun heq y hy ↦ heq ▸ supportMin_le_of_mem ha hy, fun hle ↦ ?_⟩
  obtain ⟨ω, hω, hmin⟩ :=
    exists_mem_support_orthantDot_eq_supportMin (newtonPolyhedron_nonempty_iff.mp ⟨z, hz⟩) ha
  exact le_antisymm
    ((hle (finsuppToReal ω) (finsuppToReal_mem_newtonPolyhedron hω)).trans_eq hmin)
    (supportMin_le_of_mem ha hz)

/-- For nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the first meet locus $F(a)$ is nonempty. -/
theorem firstMeetLocus_nonempty {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) : (firstMeetLocus S a).Nonempty :=
  let ⟨ω, hω, heq⟩ := exists_mem_support_orthantDot_eq_supportMin hS ha
  ⟨finsuppToReal ω, finsuppToReal_mem_newtonPolyhedron hω, heq⟩

/-- The first meet locus $F(a)$ is convex in $\mathbb{R}^n$. -/
theorem convex_firstMeetLocus {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) :
    Convex ℝ (firstMeetLocus S a) := fun _ hx _ hy c₁ c₂ hc₁ hc₂ hc₁₂ ↦
  ⟨(convex_newtonPolyhedron S) hx.1 hy.1 hc₁ hc₂ hc₁₂, by
    rw [orthantDot_add_right, orthantDot_smul_right, orthantDot_smul_right, hx.2, hy.2, ← add_mul,
      hc₁₂, one_mul]⟩

/-- The first meet locus $F(a)$ is topologically closed in $\mathbb{R}^n$. -/
theorem isClosed_firstMeetLocus {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a : Fin n → ℝ) :
    IsClosed (firstMeetLocus S a) := by
  have heq : firstMeetLocus S a =
      newtonPolyhedron S ∩ {z : Fin n → ℝ | orthantDotCLM a z = supportMin S a} := by ext z; simp
  exact heq ▸ (isClosed_newtonPolyhedron S).inter
    (isClosed_eq (orthantDotCLM a).continuous continuous_const)

/-- For $a \in \mathbb{R}_{\ge 0}^n$, the first meet locus $F(a)$ is an exposed subset of
$\Gamma(S)$. -/
theorem isExposed_firstMeetLocus {n : ℕ} (S : Set (Fin n →₀ ℕ)) {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) : IsExposed ℝ (newtonPolyhedron S) (firstMeetLocus S a) :=
  firstMeetLocus_eq_toExposed S ha ▸ ContinuousLinearMap.toExposed.isExposed

/-- For $a \in \mathbb{R}_{\ge 0}^n$, the first meet locus $F(a)$ is an extreme subset of
$\Gamma(S)$. -/
theorem isExtreme_firstMeetLocus {n : ℕ} {S : Set (Fin n →₀ ℕ)} {a : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) : IsExtreme ℝ (newtonPolyhedron S) (firstMeetLocus S a) :=
  (isExposed_firstMeetLocus S ha).isExtreme

/-- For nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the first meet locus $F(a)$ is a face of
$\Gamma(S)$. -/
theorem isFaceOfNewtonPolyhedron_firstMeetLocus {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    IsFaceOfNewtonPolyhedron S (firstMeetLocus S a) :=
  ⟨firstMeetLocus_nonempty hS ha, isExposed_firstMeetLocus S ha⟩

/-- A subset $\tau \subseteq \mathbb{R}^n$ is a face of a nonempty Newton polyhedron $\Gamma(S)$
if and only if $\tau = F(a)$ for some covector $a \in \mathbb{R}_{\ge 0}^n$. -/
theorem isFaceOfNewtonPolyhedron_iff_exists_firstMeetLocus {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {τ : Set (Fin n → ℝ)} :
    IsFaceOfNewtonPolyhedron S τ ↔ ∃ a ∈ nonnegOrthant n, firstMeetLocus S a = τ := by
  refine ⟨fun ⟨hτne, hexp⟩ ↦ ?_,
    fun ⟨a, ha, hτ⟩ ↦ hτ ▸ isFaceOfNewtonPolyhedron_firstMeetLocus hS ha⟩
  obtain ⟨l, rfl⟩ := hexp hτne
  obtain ⟨a, ha_eq⟩ := exists_orthantDotCLM_eq (-l)
  have hl : l = -orthantDotCLM a := by rw [← ha_eq, neg_neg]
  obtain ⟨x₀, hx₀P, hx₀max⟩ := hτne
  have ha : a ∈ nonnegOrthant n := fun i ↦ by
    have hineq := hx₀max (x₀ + Pi.single i (1 : ℝ))
      (add_mem_newtonPolyhedron hx₀P (single_one_mem_nonnegOrthant i))
    simp only [hl, neg_apply, orthantDotCLM_apply, neg_le_neg_iff, orthantDot_add_right,
      orthantDot_single_one] at hineq
    linarith
  exact ⟨a, ha, (firstMeetLocus_eq_toExposed S ha).trans (hl ▸ rfl)⟩

/-- For nonempty $S$, the first meet locus of $0$ is the entire Newton polyhedron $\Gamma(S)$. -/
theorem firstMeetLocus_zero {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty) :
    firstMeetLocus S 0 = newtonPolyhedron S := by ext z; simp [supportMin_zero hS]

/-- For nonempty $S$, $\Gamma(S)$ itself is a face of $\Gamma(S)$. -/
theorem isFaceOfNewtonPolyhedron_newtonPolyhedron {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) : IsFaceOfNewtonPolyhedron S (newtonPolyhedron S) :=
  ⟨newtonPolyhedron_nonempty_iff.mpr hS, IsExposed.refl _⟩

/-- For nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the first meet locus $F(a)$ is a proper face
of $\Gamma(S)$ if and only if $a \neq 0$. -/
theorem isProperFace_firstMeetLocus_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    IsProperFaceOfNewtonPolyhedron S (firstMeetLocus S a) ↔ a ≠ 0 := by
  rw [isProperFaceOfNewtonPolyhedron_iff]
  refine ⟨fun ⟨_, hne⟩ ha0 ↦ hne (ha0 ▸ firstMeetLocus_zero hS), fun ha0 ↦
    ⟨isFaceOfNewtonPolyhedron_firstMeetLocus hS ha, fun heq ↦ ?_⟩⟩
  obtain ⟨i, hai⟩ := Function.ne_iff.mp ha0
  have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
  obtain ⟨z₀, hz₀⟩ := firstMeetLocus_nonempty hS ha
  have hz₁F : z₀ + Pi.single i (1 : ℝ) ∈ firstMeetLocus S a :=
    heq.symm ▸ add_mem_newtonPolyhedron hz₀.1 (single_one_mem_nonnegOrthant i)
  have hdot := hz₁F.2
  rw [orthantDot_add_right, hz₀.2, orthantDot_single_one] at hdot
  linarith

/-- **Compactness criterion for faces**: for nonempty $S$ and $a \in \mathbb{R}_{\ge 0}^n$, the
first meet locus $F(a)$ is compact if and only if $a$ lies in the strictly positive orthant
$\mathbb{R}_{> 0}^n$. -/
theorem isCompact_firstMeetLocus_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    IsCompact (firstMeetLocus S a) ↔ a ∈ posOrthant n := by
  refine ⟨fun hcomp i ↦ lt_of_le_of_ne (ha i) fun hai ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨z₀, hz₀P, hz₀eq⟩ := firstMeetLocus_nonempty hS ha
    obtain ⟨M, hM⟩ := (hcomp.image (continuous_apply i)).bddAbove
    let t : ℝ := max 0 (M - z₀ i + 1)
    have hztF : z₀ + t • Pi.single i (1 : ℝ) ∈ firstMeetLocus S a :=
      ⟨add_mem_newtonPolyhedron hz₀P
        (smul_mem_nonnegOrthant (le_max_left _ _) (single_one_mem_nonnegOrthant i)), by
        rw [orthantDot_add_right, orthantDot_smul_right, hz₀eq, orthantDot_single_one, ← hai,
          mul_zero, add_zero]⟩
    have hle : z₀ i + t ≤ M := by
      simpa using hM (mem_image_of_mem (fun z : Fin n → ℝ ↦ z i) hztF)
    linarith [le_max_right (0 : ℝ) (M - z₀ i + 1)]
  · refine (isCompact_univ_pi fun i : Fin n ↦
      isCompact_Icc (a := (0 : ℝ)) (b := supportMin S a / a i)).of_isClosed_subset
      (isClosed_firstMeetLocus S a) fun z hz i _ ↦ ?_
    have hz_nonneg : z ∈ nonnegOrthant n := newtonPolyhedron_subset_nonnegOrthant S hz.1
    refine ⟨hz_nonneg i, (le_div_iff₀' (hpos i)).mpr ?_⟩
    rw [← hz.2, orthantDot_def]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha j) (hz_nonneg j)) (Finset.mem_univ i)

private theorem firstMeetLocus_eq_convexHull_filter_add {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {F : Finset (Fin n →₀ ℕ)} (hFS : (F : Set (Fin n →₀ ℕ)) ⊆ S)
    (hF : orthantUnion S = orthantUnion (F : Set (Fin n →₀ ℕ)))
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    firstMeetLocus S a =
      convexHull ℝ
        (finsuppToReal ''
          ((F.filter fun ω ↦ orthantDot a (finsuppToReal ω) = supportMin S a :
              Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) +
        {v ∈ nonnegOrthant n |
          ∀ i, i ∉ (Finset.univ.filter fun i : Fin n ↦ a i = 0) → v i = 0} := by
  classical
  let F_a : Finset (Fin n →₀ ℕ) :=
    F.filter fun ω ↦ orthantDot a (finsuppToReal ω) = supportMin S a
  let I_a : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i = 0
  refine Subset.antisymm (fun z ⟨hzP, hzdot⟩ ↦ ?_) ?_
  · rw [newtonPolyhedron_eq_convexHull_add_nonnegOrthant hF] at hzP
    obtain ⟨x, hx, v, hv, rfl⟩ := hzP
    have hxP : x ∈ newtonPolyhedron S := by
      rw [newtonPolyhedron_eq_convexHull_add_nonnegOrthant hF]
      exact ⟨x, hx, 0, zero_mem_nonnegOrthant n, add_zero x⟩
    have hx_ge : supportMin S a ≤ orthantDot a x := supportMin_le_of_mem ha hxP
    have hv_ge : 0 ≤ orthantDot a v := orthantDot_nonneg ha hv
    rw [orthantDot_add_right] at hzdot
    have hxdot : orthantDot a x = supportMin S a := by linarith
    have hvdot : orthantDot a v = 0 := by linarith
    refine ⟨x, ?_, v, ⟨hv, fun i hi ↦ ?_⟩, rfl⟩
    · obtain ⟨ω₀, hω₀F, hω₀eq⟩ := exists_mem_finset_orthantDot_eq_supportMin hS hFS hF ha
      have hω₀Fa : ω₀ ∈ F_a := Finset.mem_filter.mpr ⟨hω₀F, hω₀eq⟩
      obtain ⟨ι, _, w, p, hw₀, hw₁, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
      have hterm_zero : ∀ j : ι, w j * (orthantDot a (p j) - supportMin S a) = 0 := by
        have hlin : orthantDot a (∑ j : ι, w j • p j) = ∑ j : ι, w j * orthantDot a (p j) := by
          simpa only [orthantDotCLM_apply, orthantDot_smul_right] using
            map_sum (orthantDotCLM a) (fun j ↦ w j • p j) Finset.univ
        have hsum_eq : ∑ j : ι, w j * (orthantDot a (p j) - supportMin S a) = 0 := by
          calc
            ∑ j : ι, w j * (orthantDot a (p j) - supportMin S a) =
                (∑ j : ι, w j * orthantDot a (p j)) - (∑ j : ι, w j) * supportMin S a := by
              simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = 0 := by rw [← hlin, hw₁]; linarith
        refine fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ?_).mp
          hsum_eq j (Finset.mem_univ j)
        obtain ⟨ω, hωF, hωp⟩ := hp k; rw [← hωp]
        exact mul_nonneg (hw₀ k) (sub_nonneg.mpr
          (supportMin_le_of_mem ha (finsuppToReal_mem_newtonPolyhedron (hFS hωF))))
      let q : ι → Fin n → ℝ := fun j ↦ if w j = 0 then finsuppToReal ω₀ else p j
      refine mem_convexHull_of_exists_fintype w q hw₀ hw₁ (fun j ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ by dsimp [q]; split_ifs with hwj <;> simp [hwj])
      dsimp [q]; split_ifs with hwj
      · exact mem_image_of_mem _ hω₀Fa
      · obtain ⟨ω, hωF, hωp⟩ := hp j
        have hsub0 := (mul_eq_zero.mp (hterm_zero j)).resolve_left hwj
        exact hωp ▸ mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hωF, by rw [hωp]; linarith⟩)
    · have hai_ne : a i ≠ 0 := by simpa [I_a] using hi
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (ha j) (hv j)).mp hvdot i (Finset.mem_univ i))).resolve_left hai_ne
  · rintro _ ⟨x, hx, v, ⟨hv, hv0⟩, rfl⟩
    have hxF : x ∈ firstMeetLocus S a := convexHull_min (fun _ h ↦ by
      rcases h with ⟨ω, hωFa, rfl⟩
      exact ⟨finsuppToReal_mem_newtonPolyhedron (hFS (Finset.mem_filter.mp hωFa).1),
        (Finset.mem_filter.mp hωFa).2⟩) (convex_firstMeetLocus S a) hx
    have hvdot : orthantDot a v = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ I_a; · simp [(Finset.mem_filter.mp hi).2]
      · simp [hv0 i hi]
    exact ⟨add_mem_newtonPolyhedron hxF.1 hv, by rw [orthantDot_add_right, hxF.2, hvdot, add_zero]⟩

/-- **Finiteness of faces**: every local Newton polyhedron $\Gamma(S)$ has only finitely many
faces. -/
theorem finite_isFaceOfNewtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    {τ | IsFaceOfNewtonPolyhedron S τ}.Finite := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine Set.Finite.subset finite_empty fun τ hτ ↦ ?_
    obtain ⟨x, hx⟩ := hτ.1; have hx_mem := hτ.2.subset hx; simp at hx_mem
  · obtain ⟨F, hFS, hF⟩ := exists_finset_orthantUnion_eq S
    let P : Finset (Finset (Fin n →₀ ℕ) × Finset (Fin n)) :=
      F.powerset ×ˢ (Finset.univ : Finset (Fin n)).powerset
    let φ : Finset (Fin n →₀ ℕ) × Finset (Fin n) → Set (Fin n → ℝ) := fun p ↦
      convexHull ℝ (finsuppToReal '' (p.1 : Set (Fin n →₀ ℕ))) +
        {v ∈ nonnegOrthant n | ∀ i, i ∉ p.2 → v i = 0}
    refine (P.finite_toSet.image φ).subset fun τ hτ ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (isFaceOfNewtonPolyhedron_iff_exists_firstMeetLocus hS).mp hτ
    exact ⟨(F.filter fun ω ↦ orthantDot a (finsuppToReal ω) = supportMin S a,
      Finset.univ.filter fun i : Fin n ↦ a i = 0),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ F),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
      (firstMeetLocus_eq_convexHull_filter_add hS hFS hF ha).symm⟩

/-- Every local Newton polyhedron $\Gamma(S)$ has only finitely many proper faces. -/
theorem finite_isProperFaceOfNewtonPolyhedron {n : ℕ} (S : Set (Fin n →₀ ℕ)) :
    {τ | IsProperFaceOfNewtonPolyhedron S τ}.Finite :=
  (finite_isFaceOfNewtonPolyhedron S).subset fun _ h ↦ h.1

/-- For nonempty $S$, $k \in \mathbb{N}^n$, and $\omega \in S$, the embedded exponent
$\iota(\omega)$ lies in $F(k)$ if and only if $k \cdot \omega = m_{\mathbb{N}}(k)$. -/
theorem finsuppToReal_mem_firstMeetLocus_natVecToReal_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {ω : Fin n →₀ ℕ} (hω : ω ∈ S) (k : Fin n → ℕ) :
    finsuppToReal ω ∈ firstMeetLocus S (natVecToReal k) ↔
      ∑ i, k i * ω i = natSupportMin S k := by
  rw [mem_firstMeetLocus_iff, and_iff_right (finsuppToReal_mem_newtonPolyhedron hω),
    orthantDot_natVecToReal_finsuppToReal, ← coe_natSupportMin hS k, Nat.cast_inj]

/-- **Strict integer valuation gap off the first meet locus**: for nonempty $S$,
$k \in \mathbb{N}^n$, and $\omega \in S$, $\iota(\omega) \notin F(k)$ if and only if
$m_{\mathbb{N}}(k) + 1 \le \sum_{i=1}^n k_i \omega_i$. -/
theorem finsuppToReal_notMem_firstMeetLocus_natVecToReal_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) {ω : Fin n →₀ ℕ} (hω : ω ∈ S) (k : Fin n → ℕ) :
    finsuppToReal ω ∉ firstMeetLocus S (natVecToReal k) ↔
      natSupportMin S k + 1 ≤ ∑ i, k i * ω i := by
  rw [finsuppToReal_mem_firstMeetLocus_natVecToReal_iff hS hω k]
  have hle := natSupportMin_le hω k; omega

/-- The cone $\Delta_\tau = \{a \in \mathbb{R}_{\ge 0}^n \mid F(a) = \tau\}$ associated to a subset
$\tau \subseteq \mathbb{R}^n$. -/
def associatedCone {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {a ∈ nonnegOrthant n | firstMeetLocus S a = τ}

/-- Explicit set-builder formula for `associatedCone`. -/
theorem associatedCone_def {n : ℕ} (S : Set (Fin n →₀ ℕ)) (τ : Set (Fin n → ℝ)) :
    associatedCone S τ = {a ∈ nonnegOrthant n | firstMeetLocus S a = τ} := by rfl

@[simp, grind =]
theorem mem_associatedCone_iff {n : ℕ} {S : Set (Fin n →₀ ℕ)} {τ : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} :
    a ∈ associatedCone S τ ↔ a ∈ nonnegOrthant n ∧ firstMeetLocus S a = τ := Iff.rfl

/-- Equivalence relation on $\mathbb{R}_{\ge 0}^n$ identifying two covectors $a, a'$ when they have
the same first meet locus $F(a) = F(a')$. -/
def firstMeetSetoid {n : ℕ} (S : Set (Fin n →₀ ℕ)) : Setoid (nonnegOrthant n) :=
  Setoid.ker fun a : nonnegOrthant n ↦ firstMeetLocus S a.1

@[simp]
theorem firstMeetSetoid_rel_iff {n : ℕ} (S : Set (Fin n →₀ ℕ)) (a a' : nonnegOrthant n) :
    (firstMeetSetoid S).r a a' ↔ firstMeetLocus S a.1 = firstMeetLocus S a'.1 := Iff.rfl

/-- The cones `associatedCone S τ` are pairwise disjoint across any family of subsets $\tau$. -/
theorem pairwiseDisjoint_associatedCone {n : ℕ} (S : Set (Fin n →₀ ℕ))
    (𝒜 : Set (Set (Fin n → ℝ))) : 𝒜.PairwiseDisjoint (associatedCone S) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦ hne (ha₁.2.symm.trans ha₂.2)

/-- For nonempty $S$, the cone associated to the full Newton polyhedron $\Gamma(S)$ is the
singleton $\{0\}$. -/
theorem associatedCone_newtonPolyhedron_eq_singleton_zero {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) : associatedCone S (newtonPolyhedron S) = {0} := by
  ext a; simp only [mem_associatedCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨ha, heq⟩ ↦ ?_, fun ha0 ↦ ha0 ▸ ⟨zero_mem_nonnegOrthant n, firstMeetLocus_zero hS⟩⟩
  by_contra ha0; exact ((isProperFace_firstMeetLocus_iff hS ha).mpr ha0).2 heq

/-- Zero never belongs to the cone associated to a proper face of $\Gamma(S)$. -/
theorem zero_notMem_associatedCone_of_isProperFace {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    {τ : Set (Fin n → ℝ)} (hτ : IsProperFaceOfNewtonPolyhedron S τ) :
    (0 : Fin n → ℝ) ∉ associatedCone S τ :=
  let hS : S.Nonempty := newtonPolyhedron_nonempty_iff.mp (hτ.1.1.mono hτ.1.subset)
  fun h0 ↦ hτ.2 (h0.2.symm.trans (firstMeetLocus_zero hS))

/-- **Normal-cone partition of the nonnegative orthant**: for nonempty $S$,
$\mathbb{R}_{\ge 0}^n$ decomposes into $\{0\}$ together with the cones $\Delta_\tau$ indexed by
all proper faces $\tau$ of $\Gamma(S)$. -/
theorem nonnegOrthant_eq_zero_union_biUnion_properFaces {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) :
    nonnegOrthant n =
      {0} ∪ ⋃ τ ∈ {τ | IsProperFaceOfNewtonPolyhedron S τ}, associatedCone S τ := by
  ext a
  simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, mem_associatedCone_iff]
  refine ⟨fun ha ↦ ?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl rfl
    · exact Or.inr ⟨firstMeetLocus S a, (isProperFace_firstMeetLocus_iff hS ha).mpr ha0, ha, rfl⟩
  · rintro (rfl | ⟨τ, -, ha, -⟩)
    · exact zero_mem_nonnegOrthant n
    · exact ha

/-- For nonempty $S$ and every covector $a \in \mathbb{R}_{\ge 0}^n$, there exists a unique face
$\tau$ of $\Gamma(S)$ whose associated cone $\Delta_\tau$ contains $a$. -/
theorem existsUnique_face_mem_associatedCone {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    ∃! τ, IsFaceOfNewtonPolyhedron S τ ∧ a ∈ associatedCone S τ :=
  ⟨firstMeetLocus S a, ⟨isFaceOfNewtonPolyhedron_firstMeetLocus hS ha, ha, rfl⟩,
    fun _ ⟨_, _, hτ⟩ ↦ hτ.symm⟩

/-- For nonempty $S$ and every integer multi-index $k \in \mathbb{N}^n$, there exists a unique face
$\tau$ of $\Gamma(S)$ such that $\iota(k) \in \Delta_\tau$. -/
theorem existsUnique_face_natVecToReal_mem_associatedCone {n : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : S.Nonempty) (k : Fin n → ℕ) :
    ∃! τ, IsFaceOfNewtonPolyhedron S τ ∧ natVecToReal k ∈ associatedCone S τ :=
  existsUnique_face_mem_associatedCone hS (natVecToReal_mem_nonnegOrthant k)

/-- For nonempty $S$, every associated cone $\Delta_\tau$ is convex in $\mathbb{R}^n$. -/
theorem convex_associatedCone {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : S.Nonempty)
    (τ : Set (Fin n → ℝ)) : Convex ℝ (associatedCone S τ) := by
  rintro a₁ ⟨ha₁, rfl⟩ a₂ ⟨ha₂, heq₂⟩ c₁ c₂ hc₁ hc₂ hc₁₂
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hc₁₂; subst hc₁₂
    simpa [heq₂] using (show a₂ ∈ associatedCone S (firstMeetLocus S a₁) from ⟨ha₂, heq₂⟩)
  rcases eq_or_lt_of_le hc₂ with rfl | _
  · rw [add_zero] at hc₁₂; subst hc₁₂; simp [ha₁]
  have ha_comb : c₁ • a₁ + c₂ • a₂ ∈ nonnegOrthant n :=
    add_mem_nonnegOrthant (smul_mem_nonnegOrthant hc₁ ha₁) (smul_mem_nonnegOrthant hc₂ ha₂)
  obtain ⟨z₀, hz₀⟩ := firstMeetLocus_nonempty hS ha₁
  have hz₀₂ : z₀ ∈ firstMeetLocus S a₂ := heq₂ ▸ hz₀
  have hmin_eq : supportMin S (c₁ • a₁ + c₂ • a₂) =
      c₁ * supportMin S a₁ + c₂ * supportMin S a₂ := by
    refine le_antisymm ?_ (le_csInf ((newtonPolyhedron_nonempty_iff.mpr hS).image _) ?_)
    · calc
        supportMin S (c₁ • a₁ + c₂ • a₂) ≤ orthantDot (c₁ • a₁ + c₂ • a₂) z₀ :=
          supportMin_le_of_mem ha_comb hz₀.1
        _ = c₁ * supportMin S a₁ + c₂ * supportMin S a₂ := by simp [hz₀.2, hz₀₂.2]
    · rintro _ ⟨y, hy, rfl⟩; simp only [orthantDot_add_left, orthantDot_smul_left]
      exact add_le_add (mul_le_mul_of_nonneg_left (supportMin_le_of_mem ha₁ hy) hc₁)
        (mul_le_mul_of_nonneg_left (supportMin_le_of_mem ha₂ hy) hc₂)
  refine ⟨ha_comb, Subset.antisymm (fun z ⟨hzP, hzdot⟩ ↦ ?_) (fun z hz ↦ ?_)⟩
  · refine ⟨hzP, le_antisymm ?_ (supportMin_le_of_mem ha₁ hzP)⟩
    by_contra! hlt
    have hge₂ : supportMin S a₂ ≤ orthantDot a₂ z := supportMin_le_of_mem ha₂ hzP
    rw [orthantDot_add_left, orthantDot_smul_left, orthantDot_smul_left, hmin_eq] at hzdot
    linarith [mul_lt_mul_of_pos_left hlt hc₁_pos, mul_le_mul_of_nonneg_left hge₂ hc₂]
  · have hz₂ : z ∈ firstMeetLocus S a₂ := heq₂ ▸ hz
    exact ⟨hz.1, by rw [orthantDot_add_left, orthantDot_smul_left, orthantDot_smul_left,
      hz.2, hz₂.2, hmin_eq]⟩

end PaperLib.NewtonPolyhedron
