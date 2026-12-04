module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Classical Split Root Gindikin–Karpelevich Evaluations and Global Adelic Zeta Ratios

Concrete lattice positive root constructions, coroot involutions, explicit Gindikin–Karpelevich
intertwining products for the split classical reductive groups of types $A_{n-1}$ ($\mathrm{GL}_n$),
$B_n$ ($\mathrm{SO}_{2n+1}$), $C_n$ ($\mathrm{Sp}_{2n}$), and $D_n$ ($\mathrm{SO}_{2n}$), longest
Weyl-element Plancherel inversion, Steinberg kernel vanishing, parabolic and Borel geometric
telescoping, and global adelic Euler-product assembly to completed Riemann and Dirichlet zeta
ratios under standard Lean axioms.

## Main Definitions

- `upperPairs`, `euclidNormSq`, `corootVec`, `torusEval`: strictly upper index pairs on `Fin n`,
  integer squared Euclidean norm, integer coroot map `α ↦ 2 α / ‖α‖₂²` on `Fin n → ℤ`, and
  dual-torus evaluation `β(z) = ∏ k, z_k ^ β(k)`.
- `typeAPosRoots`, `typeBPosRoots`, `typeCPosRoots`, `typeDPosRoots`: positive root sets inside
  `Finset (Fin n → ℤ)` for the four split classical root families.
- `gkFactor`, `corootGKProduct`, `directRootGKProduct`, `typeAGKProduct`, `typeBGKProduct`,
  `typeCGKProduct`, `typeDGKProduct`: abstract lattice and explicit coordinate Gindikin–Karpelevich
  products over Satake parameters `z : Fin n → ℂ`.
- `localZetaGKFactor`, `localDirichletGKFactor`, `archimedeanZetaGKFactor`,
  `archimedeanTypeAGKProduct`, `gl3WeylWitness`: local prime and archimedean intertwining factors
  and the explicit `GL₃` doubled-Weyl spectral witness `![4, 2, 0]`.

## Main Results

- `card_upperPairs`, `card_typeAPosRoots`, `card_typeDPosRoots`, `card_typeBPosRoots`,
  `card_typeCPosRoots`, `image_corootVec_typeBPosRoots`, `image_corootVec_typeCPosRoots`:
  exact positive root counts (`n(n-1)/2`, `n(n-1)`, `n²`) and Langlands coroot duality `Bₙ ↔ Cₙ`.
- `corootGKProduct_typeAPosRoots`, `corootGKProduct_typeBPosRoots`,
  `corootGKProduct_typeCPosRoots`, `corootGKProduct_typeDPosRoots`,
  `typeBGKProduct_eq_directRootGKProduct_typeC`, `typeCGKProduct_eq_directRootGKProduct_typeB`:
  unconditional agreement of lattice coroot products with classical coordinate formulas and
  Langlands dual-group root exchange.
- `typeAGKProduct_rev_eq`, `typeAGKProduct_rev_mul`, `typeAGKProduct_rev_mul_plancherel`:
  Weyl-reversal functional equation and Plancherel product formula for `GLₙ`.
- `typeAGKProduct_cons`, `typeAGKProduct_geometric_neg_eq_zero`,
  `prod_parabolic_radical_geometric`, `typeAGKProduct_geometric_pos`,
  `typeAGKProduct_geometric_pos_eq_poincare`: `(1, m)`-parabolic inductive factorization,
  Steinberg kernel vanishing at `z_i = z₀ q⁻ⁱ`, Godement–Jacquet radical telescoping, and the
  Bott–Solomon–Macdonald positive-chamber Poincaré polynomial identity at `z_i = z₀ qⁱ`.
- `hasProd_localZetaGKFactor`, `completedRiemannZeta_ratio_eq_mul_tprod`,
  `hasProd_localDirichletGKFactor`, `completedLFunction_ratio_eq_mul_tprod`,
  `global_typeAGKProduct_eq_completedZeta_ratio`, `global_typeAGKProduct_ne_zero`:
  unconditional Euler-product convergence on `1 < Re(s)` and `GLₙ(𝔸_ℚ)` intertwining assembly to
  completed Riemann and Dirichlet zeta ratios.
- `completedRiemannZeta_two_eq`, `exists_gl3_global_intertwining_witness`,
  `tendsto_primesBelow_s_eq_one_atTop`, `not_multipliable_localZetaGKFactor_one`,
  `tendsto_sub_one_mul_completedRiemannZeta_ratio`,
  `not_exists_tendsto_completedZeta_ratio_one`: explicit `s = 2` and `GL₃` analytic witnesses
  together with compiled boundary divergence and simple-pole sharpness at `s = 1`.

## References

- S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR **145** (1962), 252–255.
- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs **1**, Yale Univ. Press, 1971.
- R. P. Langlands, *On the Functional Equations Satisfied by Eisenstein Series*, Lecture Notes in
  Math. **544**, Springer, 1976.
- W. Casselman, *The unramified principal series of p-adic groups. I. The spherical function*,
  Compos. Math. **40** (1980), 387–406.
- W. Casselman and J. Shalika, *The unramified principal series of p-adic groups. II. The
  Whittaker function*, Compos. Math. **41** (1980), 207–231.
- F. Shahidi, *On certain L-functions*, Amer. J. Math. **103** (1981), 297–355.
-/

@[expose] public section

namespace AutomorphicForm.GindikinKarpelevich.ClassicalRoots

open Complex Filter Finset
open scoped Topology Real

/-! ### Part 1: Upper Index Pairs, Lattice Roots, and Langlands Coroot Duality -/

/-- Strictly upper index pairs `{(i, j) : Fin n × Fin n | i < j}` parametrizing the positive roots
of `GLₙ` (type `Aₙ₋₁`). -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 < p.2)

/-- Membership in `upperPairs n` holds if and only if `p.1 < p.2`. -/
@[simp]
theorem mem_upperPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Squared standard Euclidean norm `∑ k, α k * α k` of an integer lattice vector `α : Fin n → ℤ`.
-/
def euclidNormSq {n : ℕ} (α : Fin n → ℤ) : ℤ :=
  ∑ k : Fin n, α k * α k

/-- Integer coroot vector `α^\vee(k) = (2 * α k) / ‖α‖₂²` on `Fin n → ℤ`. -/
def corootVec {n : ℕ} (α : Fin n → ℤ) : Fin n → ℤ :=
  fun k ↦ (2 * α k) / euclidNormSq α

/-- Dual-torus character evaluation `β(z) = ∏ k : Fin n, z k ^ β k` for `β : Fin n → ℤ` and
`z : Fin n → ℂ`. -/
noncomputable def torusEval {n : ℕ} (β : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  ∏ k : Fin n, z k ^ β k

/-- Evaluation of the zero cocharacter on any Satake parameter `z` is `1`. -/
@[simp]
theorem torusEval_zero {n : ℕ} (z : Fin n → ℂ) :
    torusEval 0 z = 1 := by
  simp [torusEval]

private def rootSub {n : ℕ} (p : Fin n × Fin n) : Fin n → ℤ :=
  Pi.single p.1 1 - Pi.single p.2 1

private def rootAdd {n : ℕ} (p : Fin n × Fin n) : Fin n → ℤ :=
  Pi.single p.1 1 + Pi.single p.2 1

private def shortRoot {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  Pi.single i 1

private def longRoot {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  Pi.single i 2

/-- Positive root set `Φ⁺(Aₙ₋₁) = {eᵢ - eⱼ | i < j}` in `Fin n → ℤ`. -/
def typeAPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  (upperPairs n).image (fun p ↦ Pi.single p.1 1 - Pi.single p.2 1)

/-- Positive root set `Φ⁺(Dₙ) = {eᵢ - eⱼ | i < j} ∪ {eᵢ + eⱼ | i < j}` in `Fin n → ℤ`. -/
def typeDPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeAPosRoots n ∪ (upperPairs n).image (fun p ↦ Pi.single p.1 1 + Pi.single p.2 1)

/-- Positive root set `Φ⁺(Bₙ) = Φ⁺(Dₙ) ∪ {eᵢ | i : Fin n}` of split `SO₂ₙ₊₁` in `Fin n → ℤ`. -/
def typeBPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeDPosRoots n ∪ Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ℤ))

/-- Positive root set `Φ⁺(Cₙ) = Φ⁺(Dₙ) ∪ {2 eᵢ | i : Fin n}` of split `Sp₂ₙ` in `Fin n → ℤ`. -/
def typeCPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeDPosRoots n ∪ Finset.univ.image (fun i : Fin n ↦ Pi.single i (2 : ℤ))

/-- Exact cardinality `#(upperPairs n) = n * (n - 1) / 2` for every `n : ℕ`. -/
theorem card_upperPairs (n : ℕ) :
    (upperPairs n).card = n * (n - 1) / 2 := by
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 = p.2)
  have hdisj_ul : Disjoint (upperPairs n) lower :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (mem_upperPairs.mp h1) (Finset.mem_filter.mp h2).2
  have hdisj_ud : Disjoint (upperPairs n ∪ lower) diag := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hd : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · exact ne_of_lt (mem_upperPairs.mp h1) hd
    · exact ne_of_gt (Finset.mem_filter.mp h2).2 hd
  have huniv : (upperPairs n ∪ lower) ∪ diag = (Finset.univ : Finset (Fin n × Fin n)) := by
    ext p
    simp only [Finset.mem_union, mem_upperPairs, lower, diag, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hswap : lower.card = (upperPairs n).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun _ hp ↦ mem_upperPairs.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_upperPairs.mp hq⟩,
        rfl⟩)
  have hdiag : diag.card = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp1 p₂ hp2 heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp1).2.symm.trans (heq.trans (Finset.mem_filter.mp hp2).2)))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hc := congr_arg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisj_ud, Finset.card_union_of_disjoint hdisj_ul,
    hswap, hdiag, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
  have hn_mul : n * n = n * (n - 1) + n := by
    rcases n with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring
  omega

private theorem shortRoot_injective (n : ℕ) :
    Function.Injective (shortRoot (n := n)) := by
  intro i j heq
  by_contra hne
  have hval := congr_fun heq i
  simp [shortRoot, Pi.single_eq_of_ne hne] at hval

private theorem longRoot_injective (n : ℕ) :
    Function.Injective (longRoot (n := n)) := by
  intro i j heq
  by_contra hne
  have hval := congr_fun heq i
  simp [longRoot, Pi.single_eq_of_ne hne] at hval

private theorem single_nonneg {n : ℕ} (i k : Fin n) :
    0 ≤ (Pi.single i (1 : ℤ) : Fin n → ℤ) k := by
  by_cases h : k = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem rootSub_injOn (n : ℕ) :
    Set.InjOn (rootSub (n := n)) (upperPairs n) := by
  intro p hp q _ heq
  have hp_ne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp (Finset.mem_coe.mp hp))
  have h1 := congr_fun heq p.1
  simp only [rootSub, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hp_ne, sub_zero] at h1
  have hpq1 : p.1 = q.1 := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne, zero_sub] at h1
    have hnn := single_nonneg q.2 p.1
    omega
  have hsub : shortRoot p.2 = shortRoot q.2 := by
    ext k
    have hk := congr_fun heq k
    simp only [rootSub, shortRoot, Pi.sub_apply, hpq1] at hk ⊢
    omega
  exact Prod.ext hpq1 (shortRoot_injective n hsub)

private theorem rootAdd_injOn (n : ℕ) :
    Set.InjOn (rootAdd (n := n)) (upperPairs n) := by
  intro p hp q hq heq
  have hp_lt : p.1 < p.2 := mem_upperPairs.mp (Finset.mem_coe.mp hp)
  have hq_lt : q.1 < q.2 := mem_upperPairs.mp (Finset.mem_coe.mp hq)
  have hpq1 : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hlt | h | hgt
    · exfalso
      have hval := congr_fun heq p.1
      have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
      have hq1 : p.1 ≠ q.1 := ne_of_lt hlt
      have hq2 : p.1 ≠ q.2 := ne_of_lt (hlt.trans hq_lt)
      simp [rootAdd, Pi.single_eq_of_ne hp_ne, Pi.single_eq_of_ne hq1,
        Pi.single_eq_of_ne hq2] at hval
    · exact h
    · exfalso
      have hval := congr_fun heq q.1
      have hq_ne : q.1 ≠ q.2 := ne_of_lt hq_lt
      have hp1 : q.1 ≠ p.1 := ne_of_lt hgt
      have hp2 : q.1 ≠ p.2 := ne_of_lt (hgt.trans hp_lt)
      simp [rootAdd, Pi.single_eq_of_ne hq_ne, Pi.single_eq_of_ne hp1,
        Pi.single_eq_of_ne hp2] at hval
  have hsub : shortRoot p.2 = shortRoot q.2 := by
    ext k
    have hk := congr_fun heq k
    simp only [rootAdd, shortRoot, Pi.add_apply, hpq1] at hk ⊢
    omega
  exact Prod.ext hpq1 (shortRoot_injective n hsub)

private theorem disjoint_typeA_rootAdd (n : ℕ) :
    Disjoint (typeAPosRoots n) ((upperPairs n).image (rootAdd (n := n))) := by
  rw [Finset.disjoint_left]
  intro α hA hAdd
  rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hAdd with ⟨q, _, hq_eq⟩
  have hp_ne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
  have hval := congr_fun hq_eq p.2
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hp_ne.symm, zero_sub,
    rootAdd, Pi.add_apply] at hval
  have h1 := single_nonneg q.1 p.2
  have h2 := single_nonneg q.2 p.2
  omega

private theorem entry_le_one_of_mem_typeD {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ typeDPosRoots n) (i : Fin n) :
    α i ≤ 1 := by
  rcases Finset.mem_union.mp hα with hA | hAdd
  · rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    simp only [Pi.sub_apply]
    have h2 := single_nonneg p.2 i
    by_cases hi : i = p.1
    · subst hi
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hi]
      omega
  · rcases Finset.mem_image.mp hAdd with ⟨p, hp, rfl⟩
    have hp_ne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    simp only [Pi.add_apply]
    by_cases hi1 : i = p.1
    · subst hi1
      simp [Pi.single_eq_of_ne hp_ne]
    · by_cases hi2 : i = p.2
      · subst hi2
        simp [Pi.single_eq_of_ne hp_ne.symm]
      · simp [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]

private theorem disjoint_typeD_shortRoot (n : ℕ) :
    Disjoint (typeDPosRoots n) (Finset.univ.image (shortRoot (n := n))) := by
  rw [Finset.disjoint_left]
  intro α hD hS
  rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
  have hsum_one : (∑ k : Fin n, shortRoot i k) = 1 := by
    simp [shortRoot]
  rcases Finset.mem_union.mp hD with hA | hAdd
  · rcases Finset.mem_image.mp hA with ⟨p, _, hp_eq⟩
    have h0 : (∑ k : Fin n, shortRoot i k) = 0 := by
      rw [← hp_eq]
      simp [Finset.sum_sub_distrib]
    omega
  · rcases Finset.mem_image.mp hAdd with ⟨p, _, hp_eq⟩
    have h2 : (∑ k : Fin n, shortRoot i k) = 2 := by
      rw [← hp_eq]
      simp [Finset.sum_add_distrib]
    omega

private theorem disjoint_typeD_longRoot (n : ℕ) :
    Disjoint (typeDPosRoots n) (Finset.univ.image (longRoot (n := n))) := by
  rw [Finset.disjoint_left]
  intro α hD hL
  rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
  have hle := entry_le_one_of_mem_typeD hD i
  simp [longRoot] at hle

/-- Type `Aₙ₋₁` has `n * (n - 1) / 2` positive roots in `Fin n → ℤ`. -/
theorem card_typeAPosRoots (n : ℕ) :
    (typeAPosRoots n).card = n * (n - 1) / 2 := by
  change ((upperPairs n).image (rootSub (n := n))).card = n * (n - 1) / 2
  rw [Finset.card_image_of_injOn (rootSub_injOn n), card_upperPairs]

/-- Type `Dₙ` (`SO₂ₙ`) has `n * (n - 1)` positive roots in `Fin n → ℤ`. -/
theorem card_typeDPosRoots (n : ℕ) :
    (typeDPosRoots n).card = n * (n - 1) := by
  change (typeAPosRoots n ∪ (upperPairs n).image (rootAdd (n := n))).card = n * (n - 1)
  rw [Finset.card_union_of_disjoint (disjoint_typeA_rootAdd n), card_typeAPosRoots,
    Finset.card_image_of_injOn (rootAdd_injOn n), card_upperPairs]
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
  omega

/-- Type `Bₙ` (`SO₂ₙ₊₁`) has `n ^ 2` positive roots in `Fin n → ℤ`. -/
theorem card_typeBPosRoots (n : ℕ) :
    (typeBPosRoots n).card = n ^ 2 := by
  change (typeDPosRoots n ∪ Finset.univ.image (shortRoot (n := n))).card = n ^ 2
  rw [Finset.card_union_of_disjoint (disjoint_typeD_shortRoot n), card_typeDPosRoots,
    Finset.card_image_of_injective _ (shortRoot_injective n), Finset.card_univ, Fintype.card_fin]
  rcases n with _ | m
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

/-- Type `Cₙ` (`Sp₂ₙ`) has `n ^ 2` positive roots in `Fin n → ℤ`. -/
theorem card_typeCPosRoots (n : ℕ) :
    (typeCPosRoots n).card = n ^ 2 := by
  change (typeDPosRoots n ∪ Finset.univ.image (longRoot (n := n))).card = n ^ 2
  rw [Finset.card_union_of_disjoint (disjoint_typeD_longRoot n), card_typeDPosRoots,
    Finset.card_image_of_injective _ (longRoot_injective n), Finset.card_univ, Fintype.card_fin]
  rcases n with _ | m
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

private theorem corootVec_rootSub {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2) :
    corootVec (rootSub p) = rootSub p := by
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  have hnorm : euclidNormSq (rootSub p) = 2 := by
    rw [euclidNormSq, Fintype.sum_eq_add p.1 p.2 hne]
    · simp [rootSub, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    · intro k hk
      simp [rootSub, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
  ext k
  rw [corootVec, hnorm]
  exact Int.mul_ediv_cancel_left (rootSub p k) (by norm_num)

private theorem corootVec_rootAdd {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2) :
    corootVec (rootAdd p) = rootAdd p := by
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  have hnorm : euclidNormSq (rootAdd p) = 2 := by
    rw [euclidNormSq, Fintype.sum_eq_add p.1 p.2 hne]
    · simp [rootAdd, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    · intro k hk
      simp [rootAdd, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
  ext k
  rw [corootVec, hnorm]
  exact Int.mul_ediv_cancel_left (rootAdd p k) (by norm_num)

private theorem corootVec_shortRoot {n : ℕ} (i : Fin n) :
    corootVec (shortRoot i) = longRoot i := by
  have hnorm : euclidNormSq (shortRoot i) = 1 := by
    rw [euclidNormSq, Fintype.sum_eq_single i]
    · simp [shortRoot]
    · intro k hk
      simp [shortRoot, Pi.single_eq_of_ne hk]
  ext k
  rw [corootVec, hnorm, Int.ediv_one]
  by_cases hki : k = i
  · subst hki
    simp [shortRoot, longRoot]
  · simp [shortRoot, longRoot, Pi.single_eq_of_ne hki]

private theorem corootVec_longRoot {n : ℕ} (i : Fin n) :
    corootVec (longRoot i) = shortRoot i := by
  have hnorm : euclidNormSq (longRoot i) = 4 := by
    rw [euclidNormSq, Fintype.sum_eq_single i]
    · simp [longRoot]
    · intro k hk
      simp [longRoot, Pi.single_eq_of_ne hk]
  ext k
  rw [corootVec, hnorm]
  by_cases hki : k = i
  · subst hki
    simp [shortRoot, longRoot]
  · simp [shortRoot, longRoot, Pi.single_eq_of_ne hki]

private theorem corootVec_eq_self_of_mem_typeD {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ typeDPosRoots n) :
    corootVec α = α := by
  rcases Finset.mem_union.mp hα with hA | hAdd
  · rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    exact corootVec_rootSub (mem_upperPairs.mp hp)
  · rcases Finset.mem_image.mp hAdd with ⟨p, hp, rfl⟩
    exact corootVec_rootAdd (mem_upperPairs.mp hp)

/-- Simply-laced self-duality `(Φ⁺(Aₙ₋₁))^\vee = Φ⁺(Aₙ₋₁)` in `Fin n → ℤ`. -/
theorem image_corootVec_typeAPosRoots (n : ℕ) :
    (typeAPosRoots n).image corootVec = typeAPosRoots n := by
  ext α
  simp only [Finset.mem_image]
  refine ⟨?_, fun hα ↦ ⟨α, hα, corootVec_eq_self_of_mem_typeD (Finset.mem_union_left _ hα)⟩⟩
  rintro ⟨β, hβ, rfl⟩
  rwa [corootVec_eq_self_of_mem_typeD (Finset.mem_union_left _ hβ)]

/-- Simply-laced self-duality `(Φ⁺(Dₙ))^\vee = Φ⁺(Dₙ)` in `Fin n → ℤ`. -/
theorem image_corootVec_typeDPosRoots (n : ℕ) :
    (typeDPosRoots n).image corootVec = typeDPosRoots n := by
  ext α
  simp only [Finset.mem_image]
  refine ⟨?_, fun hα ↦ ⟨α, hα, corootVec_eq_self_of_mem_typeD hα⟩⟩
  rintro ⟨β, hβ, rfl⟩
  rwa [corootVec_eq_self_of_mem_typeD hβ]

/-- Langlands coroot duality `(Φ⁺(Bₙ))^\vee = Φ⁺(Cₙ)` mapping short roots `eᵢ` to long coroots
`2 eᵢ`. -/
theorem image_corootVec_typeBPosRoots (n : ℕ) :
    (typeBPosRoots n).image corootVec = typeCPosRoots n := by
  change (typeDPosRoots n ∪ Finset.univ.image (shortRoot (n := n))).image corootVec =
    typeDPosRoots n ∪ Finset.univ.image (longRoot (n := n))
  rw [Finset.image_union, image_corootVec_typeDPosRoots, Finset.image_image]
  congr 1
  exact Finset.image_congr fun i _ ↦ corootVec_shortRoot i

/-- Langlands coroot duality `(Φ⁺(Cₙ))^\vee = Φ⁺(Bₙ)` mapping long roots `2 eᵢ` to short coroots
`eᵢ`. -/
theorem image_corootVec_typeCPosRoots (n : ℕ) :
    (typeCPosRoots n).image corootVec = typeBPosRoots n := by
  change (typeDPosRoots n ∪ Finset.univ.image (longRoot (n := n))).image corootVec =
    typeDPosRoots n ∪ Finset.univ.image (shortRoot (n := n))
  rw [Finset.image_union, image_corootVec_typeDPosRoots, Finset.image_image]
  congr 1
  exact Finset.image_congr fun i _ ↦ corootVec_longRoot i

/-! ### Part 2: Classical Split Gindikin–Karpelevich Products and Dual Evaluation -/

/-- Single-root Gindikin–Karpelevich local factor `(1 - q⁻¹ * x) / (1 - x)`. -/
noncomputable def gkFactor (q x : ℂ) : ℂ :=
  (1 - q⁻¹ * x) / (1 - x)

/-- At `x = 0`, the local Gindikin–Karpelevich factor `(1 - q⁻¹ * 0) / (1 - 0)` equals `1`. -/
@[simp]
theorem gkFactor_zero_right (q : ℂ) :
    gkFactor q 0 = 1 := by
  simp [gkFactor]

/-- Coroot-evaluated Gindikin–Karpelevich product `∏ α ∈ Φ, (1 - q⁻¹ α^\vee(z)) / (1 - α^\vee(z))`
over a finite subset `Φ ⊆ Fin n → ℤ`. -/
noncomputable def corootGKProduct {n : ℕ} (Φ : Finset (Fin n → ℤ)) (q : ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∏ α ∈ Φ, (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)

/-- Direct character-evaluated product `∏ α ∈ Φ, (1 - q⁻¹ α(z)) / (1 - α(z))` on dual-group
roots `Φ ⊆ Fin n → ℤ`. -/
noncomputable def directRootGKProduct {n : ℕ} (Φ : Finset (Fin n → ℤ)) (q : ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∏ α ∈ Φ, (1 - q⁻¹ * torusEval α z) / (1 - torusEval α z)

/-- Explicit Type `Aₙ₋₁` (`GLₙ`) Gindikin–Karpelevich product over `upperPairs n`. -/
noncomputable def typeAGKProduct {n : ℕ} (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ p ∈ upperPairs n, (1 - q⁻¹ * (z p.1 / z p.2)) / (1 - z p.1 / z p.2)

/-- Explicit Type `Dₙ` (`SO₂ₙ`) Gindikin–Karpelevich product over `eᵢ - eⱼ` and `eᵢ + eⱼ`
(`i < j`). -/
noncomputable def typeDGKProduct {n : ℕ} (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ p ∈ upperPairs n, (1 - q⁻¹ * (z p.1 / z p.2)) / (1 - z p.1 / z p.2)) *
    (∏ p ∈ upperPairs n, (1 - q⁻¹ * (z p.1 * z p.2)) / (1 - z p.1 * z p.2))

/-- Explicit Type `Bₙ` (`SO₂ₙ₊₁`, dual group `Sp₂ₙ(ℂ)`) Gindikin–Karpelevich product with long
coroots `zᵢ²`. -/
noncomputable def typeBGKProduct {n : ℕ} (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  typeDGKProduct q z * ∏ i : Fin n, (1 - q⁻¹ * z i ^ 2) / (1 - z i ^ 2)

/-- Explicit Type `Cₙ` (`Sp₂ₙ`, dual group `SO₂ₙ₊₁(ℂ)`) Gindikin–Karpelevich product with short
coroots `zᵢ`. -/
noncomputable def typeCGKProduct {n : ℕ} (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  typeDGKProduct q z * ∏ i : Fin n, (1 - q⁻¹ * z i) / (1 - z i)

/-- In rank `0`, `typeAGKProduct` over the empty root set is `1`. -/
@[simp]
theorem typeAGKProduct_fin_zero (q : ℂ) (z : Fin 0 → ℂ) :
    typeAGKProduct q z = 1 := by
  simp [typeAGKProduct, upperPairs]

/-- In rank `1`, `typeAGKProduct` over `upperPairs 1 = ∅` is `1`. -/
@[simp]
theorem typeAGKProduct_fin_one (q : ℂ) (z : Fin 1 → ℂ) :
    typeAGKProduct q z = 1 := by
  have hempty : upperPairs 1 = ∅ := by
    ext p
    simp only [mem_upperPairs, Finset.notMem_empty, iff_false]
    omega
  simp [typeAGKProduct, hempty]

/-- In rank `0`, `typeDGKProduct` is `1`. -/
@[simp]
theorem typeDGKProduct_fin_zero (q : ℂ) (z : Fin 0 → ℂ) :
    typeDGKProduct q z = 1 := by
  simp [typeDGKProduct, upperPairs]

/-- In rank `0`, `typeBGKProduct` is `1`. -/
@[simp]
theorem typeBGKProduct_fin_zero (q : ℂ) (z : Fin 0 → ℂ) :
    typeBGKProduct q z = 1 := by
  simp [typeBGKProduct]

/-- In rank `0`, `typeCGKProduct` is `1`. -/
@[simp]
theorem typeCGKProduct_fin_zero (q : ℂ) (z : Fin 0 → ℂ) :
    typeCGKProduct q z = 1 := by
  simp [typeCGKProduct]

private theorem torusEval_rootSub {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2)
    (z : Fin n → ℂ) :
    torusEval (rootSub p) z = z p.1 / z p.2 := by
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  rw [torusEval, Fintype.prod_eq_mul p.1 p.2 hne]
  · simp [rootSub, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm, div_eq_mul_inv]
  · intro k hk
    simp [rootSub, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]

private theorem torusEval_rootAdd {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2)
    (z : Fin n → ℂ) :
    torusEval (rootAdd p) z = z p.1 * z p.2 := by
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  rw [torusEval, Fintype.prod_eq_mul p.1 p.2 hne]
  · simp [rootAdd, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
  · intro k hk
    simp [rootAdd, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]

private theorem torusEval_shortRoot {n : ℕ} (i : Fin n) (z : Fin n → ℂ) :
    torusEval (shortRoot i) z = z i := by
  rw [torusEval, Fintype.prod_eq_single i]
  · simp [shortRoot]
  · intro k hk
    simp [shortRoot, Pi.single_eq_of_ne hk]

private theorem torusEval_longRoot {n : ℕ} (i : Fin n) (z : Fin n → ℂ) :
    torusEval (longRoot i) z = z i ^ 2 := by
  rw [torusEval, Fintype.prod_eq_single i]
  · simp [longRoot]
  · intro k hk
    simp [longRoot, Pi.single_eq_of_ne hk]

/-- The lattice coroot product over `typeAPosRoots n` equals `typeAGKProduct q z`. -/
theorem corootGKProduct_typeAPosRoots {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    corootGKProduct (typeAPosRoots n) q z = typeAGKProduct q z := by
  change ∏ α ∈ (upperPairs n).image (rootSub (n := n)),
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z) = typeAGKProduct q z
  rw [Finset.prod_image (rootSub_injOn n), typeAGKProduct]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := mem_upperPairs.mp hp
  rw [corootVec_rootSub hlt, torusEval_rootSub hlt]

/-- The lattice coroot product over `typeDPosRoots n` equals `typeDGKProduct q z`. -/
theorem corootGKProduct_typeDPosRoots {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    corootGKProduct (typeDPosRoots n) q z = typeDGKProduct q z := by
  unfold corootGKProduct
  change (∏ α ∈ typeAPosRoots n ∪ (upperPairs n).image (rootAdd (n := n)),
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) = typeDGKProduct q z
  rw [Finset.prod_union (disjoint_typeA_rootAdd n)]
  have h1 : (∏ α ∈ typeAPosRoots n,
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) =
      typeAGKProduct q z :=
    corootGKProduct_typeAPosRoots q z
  rw [h1, Finset.prod_image (rootAdd_injOn n), typeDGKProduct, typeAGKProduct]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := mem_upperPairs.mp hp
  rw [corootVec_rootAdd hlt, torusEval_rootAdd hlt]

/-- The lattice coroot product over `typeBPosRoots n` (`SO₂ₙ₊₁`) equals `typeBGKProduct q z`. -/
theorem corootGKProduct_typeBPosRoots {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    corootGKProduct (typeBPosRoots n) q z = typeBGKProduct q z := by
  unfold corootGKProduct
  change (∏ α ∈ typeDPosRoots n ∪ Finset.univ.image (shortRoot (n := n)),
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) = typeBGKProduct q z
  rw [Finset.prod_union (disjoint_typeD_shortRoot n)]
  have hD : (∏ α ∈ typeDPosRoots n,
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) =
      typeDGKProduct q z :=
    corootGKProduct_typeDPosRoots q z
  rw [hD, Finset.prod_image (shortRoot_injective n).injOn, typeBGKProduct]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [corootVec_shortRoot, torusEval_longRoot]

/-- The lattice coroot product over `typeCPosRoots n` (`Sp₂ₙ`) equals `typeCGKProduct q z`. -/
theorem corootGKProduct_typeCPosRoots {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    corootGKProduct (typeCPosRoots n) q z = typeCGKProduct q z := by
  unfold corootGKProduct
  change (∏ α ∈ typeDPosRoots n ∪ Finset.univ.image (longRoot (n := n)),
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) = typeCGKProduct q z
  rw [Finset.prod_union (disjoint_typeD_longRoot n)]
  have hD : (∏ α ∈ typeDPosRoots n,
      (1 - q⁻¹ * torusEval (corootVec α) z) / (1 - torusEval (corootVec α) z)) =
      typeDGKProduct q z :=
    corootGKProduct_typeDPosRoots q z
  rw [hD, Finset.prod_image (longRoot_injective n).injOn, typeCGKProduct]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [corootVec_longRoot, torusEval_shortRoot]

private theorem corootVec_involutive_on_BC {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ typeBPosRoots n ∪ typeCPosRoots n) :
    corootVec (corootVec α) = α := by
  rcases Finset.mem_union.mp hα with hB | hC
  · rcases Finset.mem_union.mp hB with hD | hS
    · rw [corootVec_eq_self_of_mem_typeD hD, corootVec_eq_self_of_mem_typeD hD]
    · rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      change corootVec (corootVec (shortRoot i)) = shortRoot i
      rw [corootVec_shortRoot, corootVec_longRoot]
  · rcases Finset.mem_union.mp hC with hD | hL
    · rw [corootVec_eq_self_of_mem_typeD hD, corootVec_eq_self_of_mem_typeD hD]
    · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
      change corootVec (corootVec (longRoot i)) = longRoot i
      rw [corootVec_longRoot, corootVec_shortRoot]

/-- Langlands Dual Exchange (`Bₙ` vs `Cₙ`): the Gindikin–Karpelevich product of split `SO₂ₙ₊₁`
equals the direct character product over the positive roots of its dual group `Sp₂ₙ(ℂ)`. -/
theorem typeBGKProduct_eq_directRootGKProduct_typeC {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    typeBGKProduct q z = directRootGKProduct (typeCPosRoots n) q z := by
  rw [← corootGKProduct_typeBPosRoots, ← image_corootVec_typeBPosRoots, directRootGKProduct]
  have hinj : Set.InjOn (corootVec (n := n)) (typeBPosRoots n) := by
    intro α hα β hβ heq
    rw [← corootVec_involutive_on_BC (Finset.mem_union_left _ hα),
      ← corootVec_involutive_on_BC (Finset.mem_union_left _ hβ), heq]
  rw [Finset.prod_image hinj, corootGKProduct]

/-- Langlands Dual Exchange (`Cₙ` vs `Bₙ`): the Gindikin–Karpelevich product of split `Sp₂ₙ`
equals the direct character product over the positive roots of its dual group `SO₂ₙ₊₁(ℂ)`. -/
theorem typeCGKProduct_eq_directRootGKProduct_typeB {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    typeCGKProduct q z = directRootGKProduct (typeBPosRoots n) q z := by
  rw [← corootGKProduct_typeCPosRoots, ← image_corootVec_typeCPosRoots, directRootGKProduct]
  have hinj : Set.InjOn (corootVec (n := n)) (typeCPosRoots n) := by
    intro α hα β hβ heq
    rw [← corootVec_involutive_on_BC (Finset.mem_union_right _ hα),
      ← corootVec_involutive_on_BC (Finset.mem_union_right _ hβ), heq]
  rw [Finset.prod_image hinj, corootGKProduct]

/-- Global sign-flip invariance `typeDGKProduct q (-z) = typeDGKProduct q z` for `SO₂ₙ`. -/
@[simp]
theorem typeDGKProduct_neg {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    typeDGKProduct q (-z) = typeDGKProduct q z := by
  simp [typeDGKProduct, neg_div_neg_eq]

/-- Global sign-flip invariance `typeBGKProduct q (-z) = typeBGKProduct q z` for `SO₂ₙ₊₁`. -/
@[simp]
theorem typeBGKProduct_neg {n : ℕ} (q : ℂ) (z : Fin n → ℂ) :
    typeBGKProduct q (-z) = typeBGKProduct q z := by
  simp [typeBGKProduct]

/-! ### Part 3: Longest-Weyl Inversion and Plancherel Product for Type `Aₙ₋₁` -/

/-- Longest-Weyl reversal identity for `typeAGKProduct` when all Satake coordinates are non-zero. -/
theorem typeAGKProduct_rev_eq {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i : Fin n, z i ≠ 0) :
    typeAGKProduct q (fun i ↦ z (Fin.rev i)) =
      ∏ p ∈ upperPairs n, (q⁻¹ - z p.1 / z p.2) / (1 - z p.1 / z p.2) := by
  unfold typeAGKProduct
  refine Finset.prod_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_upperPairs.mpr (Fin.rev_lt_rev.mpr (mem_upperPairs.mp hp))
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Fin.rev_injective (Prod.mk.inj heq).2)
      (Fin.rev_injective (Prod.mk.inj heq).1)
  · intro p hp
    refine ⟨(Fin.rev p.2, Fin.rev p.1),
      mem_upperPairs.mpr (Fin.rev_lt_rev.mpr (mem_upperPairs.mp hp)), ?_⟩
    simp [Fin.rev_rev]
  · intro p _
    have h1 : z (Fin.rev p.1) ≠ 0 := hz (Fin.rev p.1)
    have h2 : z (Fin.rev p.2) ≠ 0 := hz (Fin.rev p.2)
    have hc : -(z (Fin.rev p.2) / z (Fin.rev p.1)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero h2 h1)
    have hnum : -(z (Fin.rev p.2) / z (Fin.rev p.1)) *
        (1 - q⁻¹ * (z (Fin.rev p.1) / z (Fin.rev p.2))) =
        q⁻¹ - z (Fin.rev p.2) / z (Fin.rev p.1) := by
      field_simp [h1, h2]
      ring
    have hden : -(z (Fin.rev p.2) / z (Fin.rev p.1)) *
        (1 - z (Fin.rev p.1) / z (Fin.rev p.2)) =
        1 - z (Fin.rev p.2) / z (Fin.rev p.1) := by
      field_simp [h1, h2]
      ring
    rw [← mul_div_mul_left _ _ hc, hnum, hden]

/-- Composite longest-Weyl intertwining scalar `c(w₀ z; q) * c(z; q)` for `GLₙ`. -/
theorem typeAGKProduct_rev_mul {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i : Fin n, z i ≠ 0) :
    typeAGKProduct q (fun i ↦ z (Fin.rev i)) * typeAGKProduct q z =
      ∏ p ∈ upperPairs n,
        ((q⁻¹ - z p.1 / z p.2) * (1 - q⁻¹ * (z p.1 / z p.2))) / (1 - z p.1 / z p.2) ^ 2 := by
  rw [typeAGKProduct_rev_eq q hz, typeAGKProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [div_mul_div_comm, sq]

/-- Plancherel normalization of `c(w₀ z; q) * c(z; q)` pulling out `q⁻¹ ^ (n * (n - 1) / 2)`. -/
theorem typeAGKProduct_rev_mul_plancherel {n : ℕ} {q : ℂ} (hq : q ≠ 0) {z : Fin n → ℂ}
    (hz : ∀ i : Fin n, z i ≠ 0) :
    typeAGKProduct q (fun i ↦ z (Fin.rev i)) * typeAGKProduct q z =
      q⁻¹ ^ (n * (n - 1) / 2) *
        ∏ p ∈ upperPairs n,
          ((1 - q * (z p.1 / z p.2)) * (1 - q⁻¹ * (z p.1 / z p.2))) /
            (1 - z p.1 / z p.2) ^ 2 := by
  rw [typeAGKProduct_rev_mul q hz, ← card_upperPairs n, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hfac : q⁻¹ - z p.1 / z p.2 = q⁻¹ * (1 - q * (z p.1 / z p.2)) := by
    rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  rw [hfac, mul_assoc, mul_div_assoc]

/-! ### Part 4: Parabolic Induction Split, Steinberg Kernel, and Geometric Telescoping -/

/-- `(1, m)`-parabolic decomposition of `typeAGKProduct` on `Fin.cons u z`. -/
theorem typeAGKProduct_cons {m : ℕ} (q u : ℂ) (z : Fin m → ℂ) :
    typeAGKProduct q (Fin.cons u z) =
      (∏ j : Fin m, (1 - q⁻¹ * (u / z j)) / (1 - u / z j)) * typeAGKProduct q z := by
  let headSet : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.image (fun j : Fin m ↦ ((0 : Fin (m + 1)), j.succ))
  let tailSet : Finset (Fin (m + 1) × Fin (m + 1)) :=
    (upperPairs m).image (fun p : Fin m × Fin m ↦ (p.1.succ, p.2.succ))
  have hdisj : Disjoint headSet tailSet := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_image.mp hr1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hr2 with ⟨p, _, hp_eq⟩
    exact Fin.succ_ne_zero p.1 (Prod.mk.inj hp_eq).1
  have hunion : upperPairs (m + 1) = headSet ∪ tailSet := by
    ext ⟨a, b⟩
    simp only [mem_upperPairs, Finset.mem_union, headSet, tailSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · simp
      · intro j
        have hpos : (0 : Fin (m + 1)) < j.succ := Fin.succ_pos j
        simp only [hpos, true_iff]
        exact Or.inl ⟨j, rfl⟩
    · intro i
      refine Fin.cases ?_ ?_ b
      · simp only [Fin.not_lt_zero, false_iff, not_or, not_exists, not_and]
        exact ⟨fun _ hj ↦ Fin.succ_ne_zero i (Prod.mk.inj hj).1.symm,
          fun p _ hp ↦ Fin.succ_ne_zero p.2 (Prod.mk.inj hp).2⟩
      · intro j
        simp only [Fin.succ_lt_succ_iff]
        refine ⟨fun hij ↦ Or.inr ⟨(i, j), hij, rfl⟩, ?_⟩
        rintro (⟨k, hk⟩ | ⟨p, hp, heq⟩)
        · exact absurd (Prod.mk.inj hk).1.symm (Fin.succ_ne_zero i)
        · have hi : p.1 = i := Fin.succ_inj.mp (Prod.mk.inj heq).1
          have hj : p.2 = j := Fin.succ_inj.mp (Prod.mk.inj heq).2
          rwa [← hi, ← hj]
  have hinj_head :
      Set.InjOn (fun j : Fin m ↦ ((0 : Fin (m + 1)), j.succ)) (Finset.univ : Finset (Fin m)) :=
    fun _ _ _ _ heq ↦ Fin.succ_inj.mp (Prod.mk.inj heq).2
  have hinj_tail : Set.InjOn (fun p : Fin m × Fin m ↦ (p.1.succ, p.2.succ)) (upperPairs m) :=
    fun _ _ _ _ heq ↦ Prod.ext (Fin.succ_inj.mp (Prod.mk.inj heq).1)
      (Fin.succ_inj.mp (Prod.mk.inj heq).2)
  rw [typeAGKProduct, hunion, Finset.prod_union hdisj, Finset.prod_image hinj_head,
    Finset.prod_image hinj_tail, typeAGKProduct]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- For `n ≥ 2` and `zᵢ = z₀ * q ^ (-i)`, the simple-root numerator `1 - q⁻¹ * (z 0 / z 1)`
vanishes identically. -/
theorem one_sub_inv_mul_div_geometric_neg_eq_zero {n : ℕ} (hn : 2 ≤ n) {q z₀ : ℂ}
    (hq : q ≠ 0) (hz₀ : z₀ ≠ 0) :
    let z : Fin n → ℂ := fun i ↦ z₀ * q ^ (-(i : ℤ))
    1 - q⁻¹ * (z ⟨0, by omega⟩ / z ⟨1, by omega⟩) = 0 := by
  dsimp only
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg_one]
  field_simp [hq, hz₀]
  ring

/-- Steinberg / trivial-quotient kernel vanishing: for `n ≥ 2`, `q ≠ 0`, and `z₀ ≠ 0`,
`typeAGKProduct` vanishes at the negative geometric Satake progression `zᵢ = z₀ * q ^ (-i)`. -/
theorem typeAGKProduct_geometric_neg_eq_zero {n : ℕ} (hn : 2 ≤ n) {q z₀ : ℂ}
    (hq : q ≠ 0) (hz₀ : z₀ ≠ 0) :
    typeAGKProduct q (fun i : Fin n ↦ z₀ * q ^ (-(i : ℤ))) = 0 := by
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp₀ : p₀ ∈ upperPairs n := mem_upperPairs.mpr (Fin.mk_lt_mk.mpr (by omega))
  refine Finset.prod_eq_zero hp₀ ?_
  have hnum := one_sub_inv_mul_div_geometric_neg_eq_zero hn hq hz₀
  dsimp only at hnum
  simp only [p₀, hnum, zero_div]

private theorem prod_range_telescope_ratio (c r : ℂ) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j < k + 1 → 1 - c * r ^ j ≠ 0) →
      (∏ j ∈ Finset.range (k + 1), (1 - c * r ^ (j + 1)) / (1 - c * r ^ j)) =
        (1 - c * r ^ (k + 1)) / (1 - c)
  | 0, _ => by simp
  | k + 1, hden => by
    rw [Finset.prod_range_succ,
      prod_range_telescope_ratio c r k (fun j hj1 hj2 ↦ hden j hj1 (by omega)),
      div_mul_div_cancel₀' (hden (k + 1) (by omega) (by omega))]

/-- Godement–Jacquet degenerate `(1, m)`-parabolic radical telescoping along `zⱼ = w * q ^ j`. -/
theorem prod_parabolic_radical_geometric {m : ℕ} (hm : 1 ≤ m) {q u w : ℂ}
    (hq : q ≠ 0) (hw : w ≠ 0)
    (hden : ∀ j : ℕ, 1 ≤ j → j < m → 1 - (u / w) * (q⁻¹) ^ j ≠ 0) :
    (∏ j : Fin m,
      (1 - q⁻¹ * (u / (w * q ^ (j : ℤ)))) / (1 - u / (w * q ^ (j : ℤ)))) =
      (1 - (u / w) * (q⁻¹) ^ m) / (1 - u / w) := by
  have hfin : (∏ j : Fin m,
      (1 - q⁻¹ * (u / (w * q ^ (j : ℤ)))) / (1 - u / (w * q ^ (j : ℤ)))) =
      ∏ j ∈ Finset.range m,
        (1 - (u / w) * (q⁻¹) ^ (j + 1)) / (1 - (u / w) * (q⁻¹) ^ j) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun j ↦ (1 - (u / w) * (q⁻¹) ^ (j + 1)) / (1 - (u / w) * (q⁻¹) ^ j)) m]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [zpow_natCast, pow_succ]
    have hqj : q ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hq
    have hdiv : u / (w * q ^ (j : ℕ)) = (u / w) * (q⁻¹) ^ (j : ℕ) := by
      rw [inv_pow]
      field_simp [hw, hqj]
    rw [hdiv]
    ring_nf
  rw [hfin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact prod_range_telescope_ratio (u / w) (q⁻¹) k hden

/-- Bott–Solomon–Macdonald positive-chamber telescoping: on `zᵢ = z₀ * q ^ i`, `typeAGKProduct`
evaluates to `∏ k ∈ Finset.Icc 1 (n - 1), (1 - (q⁻¹) ^ (k + 1)) / (1 - q⁻¹)`. -/
theorem typeAGKProduct_geometric_pos (n : ℕ) {q z₀ : ℂ} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hq_pow : ∀ k : ℕ, 1 ≤ k → k < n → q ^ k ≠ 1) :
    typeAGKProduct q (fun i : Fin n ↦ z₀ * q ^ (i : ℤ)) =
      ∏ k ∈ Finset.Icc 1 (n - 1), (1 - (q⁻¹) ^ (k + 1)) / (1 - q⁻¹) := by
  induction n generalizing z₀ with
  | zero =>
    simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hcons : (fun i : Fin (m + 1) ↦ z₀ * q ^ (i : ℤ)) =
          Fin.cons z₀ (fun j : Fin m ↦ (z₀ * q) * q ^ (j : ℤ)) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one, zpow_add₀ hq,
            zpow_one]
          ring
      have hw : z₀ * q ≠ 0 := mul_ne_zero hz₀ hq
      rw [hcons, typeAGKProduct_cons, ih hw (fun k hk1 hk2 ↦ hq_pow k hk1 (by omega))]
      have hdiv : z₀ / (z₀ * q) = q⁻¹ := by
        field_simp [hz₀, hq]
      have hden : ∀ j : ℕ, 1 ≤ j → j < m → 1 - (z₀ / (z₀ * q)) * (q⁻¹) ^ j ≠ 0 := by
        intro j hj1 hj2 hzero
        rw [hdiv, ← pow_succ', inv_pow, sub_eq_zero] at hzero
        exact hq_pow (j + 1) (by omega) (by omega) (inv_eq_one.mp hzero.symm)
      rw [prod_parabolic_radical_geometric hm1 hq hw hden, hdiv, ← pow_succ', Nat.add_sub_cancel]
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem]

/-- Equivalence of the positive-chamber evaluation with the symmetric-group Poincaré polynomial
`∏ k ∈ Icc 1 (n - 1), ∑ r ∈ range (k + 1), (q⁻¹) ^ r`. -/
theorem typeAGKProduct_geometric_pos_eq_poincare (n : ℕ) {q z₀ : ℂ} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hq_pow : ∀ k : ℕ, 1 ≤ k → k < n → q ^ k ≠ 1) :
    typeAGKProduct q (fun i : Fin n ↦ z₀ * q ^ (i : ℤ)) =
      ∏ k ∈ Finset.Icc 1 (n - 1), ∑ r ∈ Finset.range (k + 1), (q⁻¹) ^ r := by
  rw [typeAGKProduct_geometric_pos n hq hz₀ hq_pow]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hq1 : q ≠ 1 := by
    simpa using hq_pow 1 le_rfl (by omega)
  have h1_ne : 1 - q⁻¹ ≠ 0 := by
    intro h0
    exact hq1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  have h1 : 1 - (q⁻¹) ^ (k + 1) = (1 - q⁻¹) * ∑ r ∈ Finset.range (k + 1), (q⁻¹) ^ r := by
    calc
      1 - (q⁻¹) ^ (k + 1) = -((q⁻¹) ^ (k + 1) - 1) := by ring
      _ = -((∑ r ∈ Finset.range (k + 1), (q⁻¹) ^ r) * (q⁻¹ - 1)) := by
        rw [← geom_sum_mul (q⁻¹) (k + 1)]
      _ = (1 - q⁻¹) * ∑ r ∈ Finset.range (k + 1), (q⁻¹) ^ r := by ring
  rw [h1, mul_div_cancel_left₀ _ h1_ne]

/-! ### Part 5: Global Adelic Euler-Product Assembly to Riemann and Dirichlet Ratios -/

/-- Local Gindikin–Karpelevich zeta factor `(1 - p ^ (-(s + 1))) / (1 - p ^ (-s))` at a rational
prime `p`. -/
noncomputable def localZetaGKFactor (p : Nat.Primes) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s))

/-- Local twisted Gindikin–Karpelevich factor `(1 - χ(p) p ^ (-(s + 1))) / (1 - χ(p) p ^ (-s))`
for a complex Dirichlet character `χ`. -/
noncomputable def localDirichletGKFactor {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : Nat.Primes) (s : ℂ) : ℂ :=
  (1 - χ p * (p : ℂ) ^ (-(s + 1))) / (1 - χ p * (p : ℂ) ^ (-s))

/-- Archimedean rank-`1` Gindikin–Karpelevich factor `Gammaℝ s / Gammaℝ (s + 1)`. -/
noncomputable def archimedeanZetaGKFactor (s : ℂ) : ℂ :=
  Complex.Gammaℝ s / Complex.Gammaℝ (s + 1)

/-- Archimedean `GLₙ(ℝ)` Gindikin–Karpelevich product over `upperPairs n`. -/
noncomputable def archimedeanTypeAGKProduct {n : ℕ} (ν : Fin n → ℂ) : ℂ :=
  ∏ r ∈ upperPairs n, Complex.Gammaℝ (ν r.1 - ν r.2) / Complex.Gammaℝ (ν r.1 - ν r.2 + 1)

/-- In rank `0`, `archimedeanTypeAGKProduct` is `1`. -/
@[simp]
theorem archimedeanTypeAGKProduct_fin_zero (ν : Fin 0 → ℂ) :
    archimedeanTypeAGKProduct ν = 1 := by
  simp [archimedeanTypeAGKProduct, upperPairs]

private theorem one_sub_mul_prime_cpow_ne_zero {p : Nat.Primes} {c s : ℂ}
    (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) :
    1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have hnorm : ‖c * (p : ℂ) ^ (-s)‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  have hp_pos : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_gt1 : 1 < ((p : ℕ) : ℝ) := Nat.one_lt_cast.mpr p.prop.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_lt_zero.mpr hs)
  have hlt : ‖c * (p : ℂ) ^ (-s)‖ < 1 :=
    (norm_mul c _).symm ▸ (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hcpow
  linarith

/-- Every prime factor `localZetaGKFactor p s` is non-zero on `1 < s.re`. -/
theorem localZetaGKFactor_ne_zero (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    localZetaGKFactor p s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hnum := one_sub_mul_prime_cpow_ne_zero (p := p) (c := 1) (by simp) hs1
  have hden := one_sub_mul_prime_cpow_ne_zero (p := p) (c := 1) (by simp) hs0
  simp only [one_mul] at hnum hden
  exact div_ne_zero hnum hden

/-- Every twisted prime factor `localDirichletGKFactor χ p s` is non-zero on `1 < s.re`. -/
theorem localDirichletGKFactor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes)
    {s : ℂ} (hs : 1 < s.re) :
    localDirichletGKFactor χ p s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  exact div_ne_zero (one_sub_mul_prime_cpow_ne_zero (χ.norm_le_one p) hs1)
    (one_sub_mul_prime_cpow_ne_zero (χ.norm_le_one p) hs0)

private theorem hasProd_inv_of_ne_zero {ι : Type*} {f : ι → ℂ} {a : ℂ}
    (hf : HasProd f a) (ha : a ≠ 0) :
    HasProd (fun i ↦ (f i)⁻¹) a⁻¹ := by
  rw [HasProd] at hf ⊢
  refine (hf.inv₀ ha).congr fun S ↦ ?_
  simp [Finset.prod_inv_distrib]

/-- Unconditional Euler-product convergence (`HasProd`) of the local Gindikin–Karpelevich factors
to `riemannZeta s / riemannZeta (s + 1)` on `1 < s.re`. -/
theorem hasProd_localZetaGKFactor {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)))
      (riemannZeta s / riemannZeta (s + 1)) := by
  have hs1 : 1 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hz1 : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hs1)
  have hp_num : HasProd (fun p : Nat.Primes ↦ 1 - (p : ℂ) ^ (-(s + 1)))
      (riemannZeta (s + 1))⁻¹ := by
    simpa only [inv_inv] using hasProd_inv_of_ne_zero (riemannZeta_eulerProduct_hasProd hs1) hz1
  simpa only [div_eq_mul_inv, mul_comm] using (riemannZeta_eulerProduct_hasProd hs).mul hp_num

/-- Infinite `tprod` evaluation of the local Gindikin–Karpelevich Euler product on `1 < s.re`. -/
theorem tprod_localZetaGKFactor {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s))) =
      riemannZeta s / riemannZeta (s + 1) :=
  (hasProd_localZetaGKFactor hs).tprod_eq

/-- Convergence of partial Gindikin–Karpelevich products over `Nat.primesBelow M` as `M → ∞`. -/
theorem tendsto_primesBelow_localZetaGKFactor {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun M : ℕ ↦
      ∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)))
      atTop (𝓝 (riemannZeta s / riemannZeta (s + 1))) := by
  have hs1 : 1 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hz1 : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hs1)
  have ht := (riemannZeta_eulerProduct hs).div (riemannZeta_eulerProduct hs1) hz1
  refine ht.congr fun M ↦ ?_
  simp only [Pi.div_apply, ← Finset.prod_div_distrib, inv_div_inv]

/-- Global completed Riemann zeta ratio: multiplying the non-archimedean Euler product by
`Gammaℝ s / Gammaℝ (s + 1)` yields `completedRiemannZeta s / completedRiemannZeta (s + 1)`. -/
theorem completedRiemannZeta_ratio_eq_mul_tprod {s : ℂ} (hs : 1 < s.re) :
    (Complex.Gammaℝ s / Complex.Gammaℝ (s + 1)) *
        (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s))) =
      completedRiemannZeta s / completedRiemannZeta (s + 1) := by
  rw [tprod_localZetaGKFactor hs]
  have hs1_re : 1 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hg0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hg1 : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_one_lt_re hs),
    riemannZeta_def_of_ne_zero (Complex.ne_zero_of_one_lt_re hs1_re)]
  field_simp [hg0, hg1]

/-- Unconditional Euler-product convergence (`HasProd`) for twisted Dirichlet Gindikin–Karpelevich
factors on `1 < s.re`. -/
theorem hasProd_localDirichletGKFactor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ localDirichletGKFactor χ p s)
      (χ.LFunction s / χ.LFunction (s + 1)) := by
  have hs1 : 1 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hs1_ne_one : s + 1 ≠ 1 := fun h ↦ lt_irrefl 1 (h ▸ hs1)
  have hL1 : χ.LFunction (s + 1) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1_ne_one) (le_of_lt hs1)
  have hp_s : HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (χ.LFunction s) :=
    χ.LFunction_eq_LSeries hs ▸ DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  have hp_s1 : HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-(s + 1)))⁻¹)
      (χ.LFunction (s + 1)) :=
    χ.LFunction_eq_LSeries hs1 ▸ DirichletCharacter.LSeries_eulerProduct_hasProd χ hs1
  have hp_num : HasProd (fun p : Nat.Primes ↦ 1 - χ p * (p : ℂ) ^ (-(s + 1)))
      (χ.LFunction (s + 1))⁻¹ := by
    simpa only [inv_inv] using hasProd_inv_of_ne_zero hp_s1 hL1
  simpa only [localDirichletGKFactor, div_eq_mul_inv, mul_comm] using hp_s.mul hp_num

/-- Global completed Dirichlet `L`-ratio: multiplying the twisted Euler product by
`χ.gammaFactor s / χ.gammaFactor (s + 1)` yields
`χ.completedLFunction s / χ.completedLFunction (s + 1)`. -/
theorem completedLFunction_ratio_eq_mul_tprod {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (χ.gammaFactor s / χ.gammaFactor (s + 1)) *
        (∏' p : Nat.Primes, localDirichletGKFactor χ p s) =
      χ.completedLFunction s / χ.completedLFunction (s + 1) := by
  rw [(hasProd_localDirichletGKFactor χ hs).tprod_eq]
  have hs1_re : 1 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hg_ne : ∀ w : ℂ, 0 < w.re → χ.gammaFactor w ≠ 0 := by
    intro w hw
    rcases χ.even_or_odd with heven | hodd
    · rw [heven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · rw [hodd.gammaFactor_def]
      refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
      simp only [add_re, one_re]
      linarith
  have hg0 : χ.gammaFactor s ≠ 0 := hg_ne s (by linarith)
  have hg1 : χ.gammaFactor (s + 1) ≠ 0 := hg_ne (s + 1) (by linarith)
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl (Complex.ne_zero_of_one_lt_re hs)),
    χ.LFunction_eq_completed_div_gammaFactor (s + 1) (Or.inl (Complex.ne_zero_of_one_lt_re hs1_re))]
  field_simp [hg0, hg1]

/-! ### Part 6: Global `GLₙ(𝔸_ℚ)` Minimal Parabolic Intertwining Eigenvalue -/

/-- At every prime `p`, `typeAGKProduct` on `i ↦ p ^ (-ν i)` factors into root-difference ratios
`localZetaGKFactor p (ν r.1 - ν r.2)`. -/
theorem typeAGKProduct_prime_cpow {n : ℕ} (p : Nat.Primes) (ν : Fin n → ℂ) :
    typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i)) =
      ∏ r ∈ upperPairs n,
        (1 - (p : ℂ) ^ (-(ν r.1 - ν r.2 + 1))) / (1 - (p : ℂ) ^ (-(ν r.1 - ν r.2))) := by
  unfold typeAGKProduct
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hdiv : (p : ℂ) ^ (-ν r.1) / (p : ℂ) ^ (-ν r.2) = (p : ℂ) ^ (-(ν r.1 - ν r.2)) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have hmul : ((p : ℕ) : ℂ)⁻¹ * (p : ℂ) ^ (-(ν r.1 - ν r.2)) =
      (p : ℂ) ^ (-(ν r.1 - ν r.2 + 1)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  rw [hdiv, hmul]

private theorem hasProd_finset_prod {ι α : Type*} (S : Finset α) (f : α → ι → ℂ) (g : α → ℂ)
    (hf : ∀ a ∈ S, HasProd (f a) (g a)) :
    HasProd (fun i ↦ ∏ a ∈ S, f a i) (∏ a ∈ S, g a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [hasProd_one]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a T)).mul
        (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Unconditional Euler-product convergence (`HasProd`) of `typeAGKProduct` across all primes for
spectral parameters `ν` in the Godement convergence chamber `1 < (ν i - ν j).re` (`i < j`). -/
theorem hasProd_typeAGKProduct_prime_cpow {n : ℕ} {ν : Fin n → ℂ}
    (hν : ∀ i j : Fin n, i < j → 1 < (ν i - ν j).re) :
    HasProd (fun p : Nat.Primes ↦ typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i)))
      (∏ r ∈ upperPairs n, riemannZeta (ν r.1 - ν r.2) / riemannZeta (ν r.1 - ν r.2 + 1)) := by
  simp_rw [typeAGKProduct_prime_cpow]
  exact hasProd_finset_prod (upperPairs n) _ _
    (fun r hr ↦ hasProd_localZetaGKFactor (hν r.1 r.2 (mem_upperPairs.mp hr)))

/-- Infinite `tprod` evaluation of the `GLₙ(𝔸_ℚ)` non-archimedean intertwining Euler product. -/
theorem tprod_typeAGKProduct_prime_cpow {n : ℕ} {ν : Fin n → ℂ}
    (hν : ∀ i j : Fin n, i < j → 1 < (ν i - ν j).re) :
    (∏' p : Nat.Primes, typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) =
      ∏ r ∈ upperPairs n, riemannZeta (ν r.1 - ν r.2) / riemannZeta (ν r.1 - ν r.2 + 1) :=
  (hasProd_typeAGKProduct_prime_cpow hν).tprod_eq

/-- Global `GLₙ(𝔸_ℚ)` minimal parabolic Eisenstein intertwining identity assembling the
archimedean `Gammaℝ` product and all prime Gindikin–Karpelevich factors into completed Riemann
zeta ratios. -/
theorem global_typeAGKProduct_eq_completedZeta_ratio {n : ℕ} {ν : Fin n → ℂ}
    (hν : ∀ i j : Fin n, i < j → 1 < (ν i - ν j).re) :
    archimedeanTypeAGKProduct ν *
        (∏' p : Nat.Primes, typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) =
      ∏ r ∈ upperPairs n,
        completedRiemannZeta (ν r.1 - ν r.2) / completedRiemannZeta (ν r.1 - ν r.2 + 1) := by
  rw [tprod_typeAGKProduct_prime_cpow hν, archimedeanTypeAGKProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hlt : 1 < (ν r.1 - ν r.2).re := hν r.1 r.2 (mem_upperPairs.mp hr)
  rw [← tprod_localZetaGKFactor hlt]
  exact completedRiemannZeta_ratio_eq_mul_tprod hlt

/-- Non-vanishing of the global `GLₙ(𝔸_ℚ)` completed intertwining eigenvalue on the Godement
convergence chamber. -/
theorem global_typeAGKProduct_ne_zero {n : ℕ} {ν : Fin n → ℂ}
    (hν : ∀ i j : Fin n, i < j → 1 < (ν i - ν j).re) :
    archimedeanTypeAGKProduct ν *
        (∏' p : Nat.Primes, typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) ≠ 0 := by
  rw [global_typeAGKProduct_eq_completedZeta_ratio hν, Finset.prod_ne_zero_iff]
  intro r hr
  have hlt : 1 < (ν r.1 - ν r.2).re := hν r.1 r.2 (mem_upperPairs.mp hr)
  have hlt1 : 1 < (ν r.1 - ν r.2 + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hc_ne : ∀ w : ℂ, 1 < w.re → completedRiemannZeta w ≠ 0 := by
    intro w hw
    have hw_ne1 : w ≠ 1 := fun heq ↦ lt_irrefl 1 (heq ▸ hw)
    have hc := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ 1) (Or.inr hw_ne1) (le_of_lt hw)
    rwa [DirichletCharacter.completedLFunction_modOne_eq] at hc
  exact div_ne_zero (hc_ne _ hlt) (hc_ne _ hlt1)

/-! ### Part 7: Concrete Analytic Witnesses (`s = 2`, `GL₃`) and Sharpness at `s = 1` -/

/-- Closed-form evaluation `completedRiemannZeta 2 = π / 6`. -/
theorem completedRiemannZeta_two_eq :
    completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
  have hdef := riemannZeta_def_of_ne_zero (two_ne_zero' ℂ)
  have hg2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num,
      Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_ne : Complex.Gammaℝ 2 ≠ 0 := hg2 ▸ inv_ne_zero hpi
  rw [(div_eq_iff hg_ne).mp hdef.symm, riemannZeta_two, hg2]
  field_simp [hpi]

/-- Concrete rank-`1` witness at `s = 2`: `riemannZeta 2 / riemannZeta 3 ≠ 0`. -/
theorem riemannZeta_two_div_three_ne_zero :
    riemannZeta 2 / riemannZeta 3 ≠ 0 :=
  div_ne_zero (riemannZeta_ne_zero_of_one_le_re (by norm_num))
    (riemannZeta_ne_zero_of_one_le_re (by norm_num))

/-- Concrete evaluation of the `s = 2` Gindikin–Karpelevich Euler product to
`π ^ 2 / (6 * riemannZeta 3)`. -/
theorem tprod_localZetaGKFactor_two :
    (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-3 : ℂ)) / (1 - (p : ℂ) ^ (-2 : ℂ))) =
      (Real.pi : ℂ) ^ 2 / (6 * riemannZeta 3) := by
  have h := tprod_localZetaGKFactor (show 1 < (2 : ℂ).re by norm_num)
  rw [show -((2 : ℂ) + 1) = (-3 : ℂ) by norm_num, show (2 : ℂ) + 1 = 3 by norm_num] at h
  rw [h, riemannZeta_two, div_div]

/-- Explicit `GL₃(𝔸_ℚ)` doubled-Weyl-shift spectral parameter `ν = ![4, 2, 0]`. -/
def gl3WeylWitness : Fin 3 → ℂ :=
  ![4, 2, 0]

/-- Unconditional dominance check `1 < (gl3WeylWitness i - gl3WeylWitness j).re` for all
`i < j` in `Fin 3`. -/
theorem gl3WeylWitness_dominant :
    ∀ i j : Fin 3, i < j → 1 < (gl3WeylWitness i - gl3WeylWitness j).re := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact absurd hij (lt_irrefl _)
    · norm_num [gl3WeylWitness]
    · norm_num [gl3WeylWitness]
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
    · norm_num [gl3WeylWitness]
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

/-- Joint `GL₃(𝔸_ℚ)` non-vacuity witness: `gl3WeylWitness = ![4, 2, 0]` lies strictly inside the
Godement chamber and evaluates the global completed intertwining product to the non-zero value
`(completedRiemannZeta 2 / completedRiemannZeta 3) ^ 2 *
  (completedRiemannZeta 4 / completedRiemannZeta 5)`. -/
theorem exists_gl3_global_intertwining_witness :
    ∃ ν : Fin 3 → ℂ,
      (∀ i j : Fin 3, i < j → 1 < (ν i - ν j).re) ∧
      archimedeanTypeAGKProduct ν *
          (∏' p : Nat.Primes, typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) =
        (completedRiemannZeta 2 / completedRiemannZeta 3) ^ 2 *
          (completedRiemannZeta 4 / completedRiemannZeta 5) ∧
      archimedeanTypeAGKProduct ν *
          (∏' p : Nat.Primes, typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) ≠ 0 := by
  refine ⟨gl3WeylWitness, gl3WeylWitness_dominant, ?_,
    global_typeAGKProduct_ne_zero gl3WeylWitness_dominant⟩
  rw [global_typeAGKProduct_eq_completedZeta_ratio gl3WeylWitness_dominant]
  have hup : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hup, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h01 : gl3WeylWitness 0 - gl3WeylWitness 1 = 2 := by norm_num [gl3WeylWitness]
  have h02 : gl3WeylWitness 0 - gl3WeylWitness 2 = 4 := by norm_num [gl3WeylWitness]
  have h12 : gl3WeylWitness 1 - gl3WeylWitness 2 = 2 := by norm_num [gl3WeylWitness]
  rw [h01, h02, h12, show (2 : ℂ) + 1 = 3 by norm_num, show (4 : ℂ) + 1 = 5 by norm_num]
  ring

private theorem one_add_sum_le_prod_one_add {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + (∑ x ∈ S, f x) ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a T ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a T)
    have hT0 : ∀ x ∈ T, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hsum_nonneg : 0 ≤ ∑ x ∈ T, f x := Finset.sum_nonneg hT0
    have hmul := mul_le_mul_of_nonneg_left (ih hT0) (show 0 ≤ 1 + f a by linarith)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

private theorem real_prime_factor_s_eq_one {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-2 : ℝ)) / (1 - (p : ℝ) ^ (-1 : ℝ)) = 1 + (1 : ℝ) / p := by
  have hp1 : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by
    have hgt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
    intro h0
    have heq : (p : ℝ) = 1 := inv_eq_one.mp (sub_eq_zero.mp h0).symm
    linarith
  have hr2 : (p : ℝ) ^ (-2 : ℝ) = ((p : ℝ)⁻¹) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (Nat.cast_nonneg p),
      Real.rpow_natCast, inv_pow]
  rw [hr2, Real.rpow_neg_one (p : ℝ), one_div,
    show 1 - ((p : ℝ)⁻¹) ^ 2 = (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹) by ring,
    mul_div_cancel_left₀ _ hp1]

/-- Boundary divergence at `s = 1`: the partial Gindikin–Karpelevich Euler products over
`p ∈ Nat.primesBelow M` diverge to `+∞` as `M → ∞`. -/
theorem tendsto_primesBelow_s_eq_one_atTop :
    Tendsto (fun M : ℕ ↦
      ∏ p ∈ Nat.primesBelow M, (1 - (p : ℝ) ^ (-2 : ℝ)) / (1 - (p : ℝ) ^ (-1 : ℝ)))
      atTop atTop := by
  have hsum_div : Tendsto (fun M : ℕ ↦
      ∑ n ∈ Finset.range M, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) n)
      atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)).mp
      not_summable_one_div_on_primes
  have hsum_primes : Tendsto (fun M : ℕ ↦ ∑ p ∈ Nat.primesBelow M, (1 : ℝ) / p)
      atTop atTop := by
    refine hsum_div.congr fun M ↦ ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    rfl
  refine tendsto_atTop_mono (fun M ↦ ?_) (tendsto_atTop_add_const_left atTop 1 hsum_primes)
  have hprod_eq : (∏ p ∈ Nat.primesBelow M,
      (1 - (p : ℝ) ^ (-2 : ℝ)) / (1 - (p : ℝ) ^ (-1 : ℝ))) =
      ∏ p ∈ Nat.primesBelow M, (1 + (1 : ℝ) / p) :=
    Finset.prod_congr rfl fun _ hp ↦ real_prime_factor_s_eq_one (Nat.prime_of_mem_primesBelow hp)
  rw [hprod_eq]
  exact one_add_sum_le_prod_one_add (Nat.primesBelow M) (fun p ↦ (1 : ℝ) / p)
    (fun _ _ ↦ by positivity)

/-- Boundary sharpness at `s = 1`: `p ↦ localZetaGKFactor p 1` is not `Multipliable` in `ℂ`. -/
theorem not_multipliable_localZetaGKFactor_one :
    ¬ Multipliable (fun p : Nat.Primes ↦ localZetaGKFactor p 1) := by
  rintro ⟨L, hL⟩
  rw [HasProd] at hL
  have hnorm_tendsto : Tendsto (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, ‖localZetaGKFactor p 1‖)
      atTop (𝓝 ‖L‖) :=
    ((continuous_norm.tendsto L).comp hL).congr fun S ↦ norm_prod S _
  have hlocal_norm : ∀ p : Nat.Primes, ‖localZetaGKFactor p 1‖ = 1 + 1 / (p : ℝ) := by
    intro p
    have hp_real : localZetaGKFactor p 1 =
        (((1 - (p : ℝ) ^ (-2 : ℝ)) / (1 - (p : ℝ) ^ (-1 : ℝ)) : ℝ) : ℂ) := by
      unfold localZetaGKFactor
      rw [show -((1 : ℂ) + 1) = ((-2 : ℝ) : ℂ) by norm_num,
        show -(1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p),
        ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
      push_cast
      rfl
    rw [hp_real, Complex.norm_real, Real.norm_eq_abs, real_prime_factor_s_eq_one p.prop,
      abs_of_nonneg (by positivity)]
  have hev : ∀ᶠ S : Finset Nat.Primes in atTop,
      (∏ p ∈ S, ‖localZetaGKFactor p 1‖) < ‖L‖ + 1 :=
    hnorm_tendsto.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev with ⟨S₀, hS₀⟩
  have hsum_le : ∀ S : Finset Nat.Primes, (∑ p ∈ S, (1 / (p : ℝ))) ≤ ‖L‖ + 1 := by
    intro S
    have hsub : (∑ p ∈ S, (1 / (p : ℝ))) ≤ ∑ p ∈ S ∪ S₀, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ ↦ by positivity)
    have hlt := hS₀ (S ∪ S₀) Finset.subset_union_right
    simp_rw [hlocal_norm] at hlt
    have hbern := one_add_sum_le_prod_one_add (S ∪ S₀) (fun p : Nat.Primes ↦ 1 / (p : ℝ))
      (fun _ _ ↦ by positivity)
    linarith
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ ↦ by positivity) hsum_le)

/-- Boundary sharpness at `s = 1`: no complex limit `L` satisfies `HasProd` for the `s = 1`
Gindikin–Karpelevich prime factors `(1 - p ^ (-(1 + 1))) / (1 - p ^ (-1))`. -/
theorem not_exists_hasProd_localZetaGKFactor_one :
    ¬ ∃ L : ℂ,
      HasProd (fun p : Nat.Primes ↦
        (1 - (p : ℂ) ^ (-((1 : ℂ) + 1))) / (1 - (p : ℂ) ^ (-(1 : ℂ)))) L := by
  rintro ⟨L, hL⟩
  exact not_multipliable_localZetaGKFactor_one ⟨L, hL⟩

/-- Simple pole of the global completed Riemann zeta ratio at `s = 1` with non-zero residue
`1 / completedRiemannZeta 2 = 6 / π`. -/
theorem tendsto_sub_one_mul_completedRiemannZeta_ratio :
    Tendsto (fun s : ℂ ↦ (s - 1) * (completedRiemannZeta s / completedRiemannZeta (s + 1)))
      (𝓝[≠] 1) (𝓝 (1 / completedRiemannZeta 2)) := by
  have hc2_ne : completedRiemannZeta 2 ≠ 0 := by
    rw [completedRiemannZeta_two_eq]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hd : DifferentiableAt ℂ completedRiemannZeta (1 + 1) :=
    differentiableAt_completedZeta (by norm_num) (by norm_num)
  have hcont_shift : ContinuousAt (fun s : ℂ ↦ completedRiemannZeta (s + 1)) 1 :=
    hd.continuousAt.comp (f := fun s : ℂ ↦ s + 1) (by fun_prop)
  have ht_den : Tendsto (fun s : ℂ ↦ completedRiemannZeta (s + 1)) (𝓝[≠] 1)
      (𝓝 (completedRiemannZeta 2)) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont_shift.tendsto
  refine (completedRiemannZeta_residue_one.div ht_den hc2_ne).congr fun s ↦ ?_
  simp only [Pi.div_apply, mul_div_assoc]

/-- Sharpness of `1 < s.re` for the completed intertwining ratio: `completedRiemannZeta s /
completedRiemannZeta (s + 1)` admits no finite limit as `s → 1` (`s ≠ 1`). -/
theorem not_exists_tendsto_completedZeta_ratio_one :
    ¬ ∃ L : ℂ,
      Tendsto (fun s : ℂ ↦ completedRiemannZeta s / completedRiemannZeta (s + 1))
        (𝓝[≠] 1) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsub : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have ht : Tendsto (fun s : ℂ ↦ s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    simpa only [sub_self] using tendsto_nhdsWithin_of_tendsto_nhds (s := ({1}ᶜ : Set ℂ)) ht
  have hmul : Tendsto (fun s : ℂ ↦ (s - 1) *
      (completedRiemannZeta s / completedRiemannZeta (s + 1))) (𝓝[≠] 1) (𝓝 (0 * L)) :=
    hsub.mul hL
  rw [zero_mul] at hmul
  have heq : (0 : ℂ) = 1 / completedRiemannZeta 2 :=
    tendsto_nhds_unique hmul tendsto_sub_one_mul_completedRiemannZeta_ratio
  rw [completedRiemannZeta_two_eq] at heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact one_div_ne_zero (div_ne_zero hpi (by norm_num)) heq.symm

end AutomorphicForm.GindikinKarpelevich.ClassicalRoots

end
