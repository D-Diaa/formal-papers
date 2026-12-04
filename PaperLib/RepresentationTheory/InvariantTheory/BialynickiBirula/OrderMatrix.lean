module

public import PaperLib.RepresentationTheory.InvariantTheory.BialynickiBirula.RootRestriction
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

/-!
# One-Parameter Subgroups, Decreasing Order Matrices, and Ambient Negative Roots

This module develops integer cocharacter pairs (`(Fin n₁ → ℤ) × (Fin n₂ → ℤ)`) with dominance,
$G$-regularity, and $\hat{G}$-regularity predicates, additive weight matrices, decreasing-order
Weyl permutations and order matrices, and $\tau$-negative ambient root characterizations for
$G = \mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ inside $\hat{G} = \mathrm{GL}_{n_1 n_2}$.

## Main declarations

* `LieAlgebra.IsDominantOPS`, `LieAlgebra.IsRegularOPS`, `LieAlgebra.IsGHatRegularOPS`,
  `LieAlgebra.opsWeightMatrix`, `LieAlgebra.opsFlattenedWeight`, `LieAlgebra.orderPerm`,
  `LieAlgebra.orderMatrix`, `LieAlgebra.negRootsOfOPS`: dominance and regularity of cocharacter
  pairs, additive weight matrices, decreasing-order Weyl permutations, order matrices, and
  $\tau$-negative ambient root sets.
-/

public section

namespace LieAlgebra

section OneParameterSubgroups

variable {n₁ n₂ : ℕ}

/-- A cocharacter pair $\tau = (x, y) \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$ of the maximal torus of $\mathrm{GL}_{n_1} \times
\mathrm{GL}_{n_2}$ is dominant when both coordinate tuples $\tau.1$ and $\tau.2$ are antitone
(non-increasing). -/
@[expose]
def IsDominantOPS (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) : Prop :=
  Antitone τ.1 ∧ Antitone τ.2

/-- Unfolding equivalence for `LieAlgebra.IsDominantOPS`. -/
@[simp, grind =]
theorem isDominantOPS_iff {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} :
    IsDominantOPS τ ↔ Antitone τ.1 ∧ Antitone τ.2 :=
  Iff.rfl

/-- A cocharacter pair $\tau = (x, y) \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$ is $G$-regular when both coordinate tuples $\tau.1$ and
$\tau.2$ are injective. -/
@[expose]
def IsRegularOPS (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) : Prop :=
  Function.Injective τ.1 ∧ Function.Injective τ.2

/-- Unfolding equivalence for `LieAlgebra.IsRegularOPS`. -/
@[simp, grind =]
theorem isRegularOPS_iff {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} :
    IsRegularOPS τ ↔ Function.Injective τ.1 ∧ Function.Injective τ.2 :=
  Iff.rfl

/-- A cocharacter pair $\tau \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$ is both dominant and $G$-regular if and only if both
coordinate tuples $\tau.1$ and $\tau.2$ are strictly decreasing (`StrictAnti`). -/
theorem isDominantOPS_and_isRegularOPS_iff {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} :
    (IsDominantOPS τ ∧ IsRegularOPS τ) ↔ StrictAnti τ.1 ∧ StrictAnti τ.2 := by
  constructor
  · rintro ⟨⟨hx1, hy1⟩, hx2, hy2⟩
    exact ⟨hx1.strictAnti_of_injective hx2, hy1.strictAnti_of_injective hy2⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hx.antitone, hy.antitone⟩, hx.injective, hy.injective⟩

/-- The additive tensor-product weight matrix $M(\tau)_{i,j} = \tau_1(i) + \tau_2(j)$ of a
cocharacter pair $\tau \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$. -/
@[expose]
def opsWeightMatrix (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁) (j : Fin n₂) : ℤ :=
  τ.1 i + τ.2 j

/-- Definitional unfolding of `LieAlgebra.opsWeightMatrix`. -/
theorem opsWeightMatrix_def (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    opsWeightMatrix τ = fun i j ↦ τ.1 i + τ.2 j :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.opsWeightMatrix`. -/
@[simp, grind =]
theorem opsWeightMatrix_apply (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁) (j : Fin n₂) :
    opsWeightMatrix τ i j = τ.1 i + τ.2 j :=
  rfl

/-- The flattened tensor-product weight vector $m(\tau) : \mathrm{Fin}(n_1 n_2) \to \mathbb{Z}$
associated with a cocharacter pair $\tau$ via `finProdFinEquiv`. -/
@[expose]
def opsFlattenedWeight (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (k : Fin (n₁ * n₂)) : ℤ :=
  opsWeightMatrix τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `LieAlgebra.opsFlattenedWeight`. -/
theorem opsFlattenedWeight_def (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (k : Fin (n₁ * n₂)) :
    opsFlattenedWeight τ k =
      opsWeightMatrix τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Evaluating `LieAlgebra.opsFlattenedWeight` at `finProdFinEquiv p` gives `τ.1 p.1 + τ.2 p.2`. -/
@[simp, grind =]
theorem opsFlattenedWeight_finProdFinEquiv (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (p : Fin n₁ × Fin n₂) :
    opsFlattenedWeight τ (finProdFinEquiv p) = τ.1 p.1 + τ.2 p.2 := by
  simp [opsFlattenedWeight_def]

/-- A cocharacter pair $\tau \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$ is $\hat{G}$-regular when its flattened weight vector
`opsFlattenedWeight τ` is injective. -/
@[expose]
def IsGHatRegularOPS (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) : Prop :=
  Function.Injective (opsFlattenedWeight τ)

/-- Unfolding equivalence for `LieAlgebra.IsGHatRegularOPS`. -/
@[simp, grind =]
theorem isGHatRegularOPS_iff {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} :
    IsGHatRegularOPS τ ↔ Function.Injective (opsFlattenedWeight τ) :=
  Iff.rfl

/-- The decreasing-order Weyl permutation $\hat{w}(\tau) \in \mathfrak{S}_{n_1 n_2}$ sorting
`opsFlattenedWeight τ` in non-increasing order (breaking ties by index order via `Tuple.sort` on the
order dual). -/
@[expose]
def orderPerm (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) : Equiv.Perm (Fin (n₁ * n₂)) :=
  Tuple.sort (fun k ↦ OrderDual.toDual (opsFlattenedWeight τ k))

/-- Definitional unfolding of `LieAlgebra.orderPerm`. -/
theorem orderPerm_def (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    orderPerm τ = Tuple.sort (fun k ↦ OrderDual.toDual (opsFlattenedWeight τ k)) :=
  rfl

/-- The order matrix $\Omega(\tau)_{i,j} = \hat{w}(\tau)^{-1}(\varphi_{n_1, n_2}(i, j))$ of a
cocharacter pair $\tau \in (\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times
(\mathrm{Fin}\, n_2 \to \mathbb{Z})$. -/
@[expose]
def orderMatrix (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁) (j : Fin n₂) : Fin (n₁ * n₂) :=
  (orderPerm τ).symm (finProdFinEquiv (i, j))

/-- Definitional unfolding of `LieAlgebra.orderMatrix`. -/
theorem orderMatrix_def (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    orderMatrix τ = fun i j ↦ (orderPerm τ).symm (finProdFinEquiv (i, j)) :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.orderMatrix`. -/
theorem orderMatrix_apply (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁) (j : Fin n₂) :
    orderMatrix τ i j = (orderPerm τ).symm (finProdFinEquiv (i, j)) :=
  rfl

/-- Applying `orderPerm τ` to `orderMatrix τ i j` recovers `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem orderPerm_orderMatrix (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁) (j : Fin n₂) :
    orderPerm τ (orderMatrix τ i j) = finProdFinEquiv (i, j) :=
  (orderPerm τ).apply_symm_apply _

/-- If `orderMatrix τ i j = k`, then `orderPerm τ k = finProdFinEquiv (i, j)`. -/
theorem orderPerm_apply_of_orderMatrix_eq {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} {i : Fin n₁}
    {j : Fin n₂} {k : Fin (n₁ * n₂)} (h : orderMatrix τ i j = k) :
    orderPerm τ k = finProdFinEquiv (i, j) := by
  subst h
  exact orderPerm_orderMatrix τ i j

/-- The order matrix `orderMatrix τ` is injective in the index pair $(i, j)$. -/
@[simp, grind =]
theorem orderMatrix_inj (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) {i₁ i₂ : Fin n₁} {j₁ j₂ : Fin n₂} :
    orderMatrix τ i₁ j₁ = orderMatrix τ i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  rw [orderMatrix_apply, orderMatrix_apply, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- For every cocharacter pair $\tau$, the flattened weights composed with `orderPerm τ` are
antitone (non-increasing). -/
theorem opsFlattenedWeight_comp_orderPerm_antitone (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    Antitone (opsFlattenedWeight τ ∘ orderPerm τ) := fun _ _ hab ↦
  Tuple.monotone_sort (fun k ↦ OrderDual.toDual (opsFlattenedWeight τ k)) hab

/-- When $\tau$ satisfies `IsGHatRegularOPS`, `orderPerm τ` agrees with `TauCeti.dominantSort` of
`opsFlattenedWeight τ`. -/
theorem IsGHatRegularOPS.orderPerm_eq_dominantSort {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)}
    (hreg : IsGHatRegularOPS τ) :
    orderPerm τ = TauCeti.dominantSort (opsFlattenedWeight τ) := by
  have heq :
      opsFlattenedWeight τ ∘ orderPerm τ =
        opsFlattenedWeight τ ∘ TauCeti.dominantSort (opsFlattenedWeight τ) :=
    Tuple.unique_antitone (opsFlattenedWeight_comp_orderPerm_antitone τ)
      (TauCeti.antitone_comp_dominantSort (opsFlattenedWeight τ))
  exact Equiv.Perm.ext fun k ↦ hreg (congr_fun heq k)

/-- When $\tau$ satisfies `IsGHatRegularOPS`, the composition `opsFlattenedWeight τ ∘ orderPerm τ`
is strictly decreasing (`StrictAnti`). -/
theorem IsGHatRegularOPS.opsFlattenedWeight_comp_orderPerm_strictAnti
    {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} (hreg : IsGHatRegularOPS τ) :
    StrictAnti (opsFlattenedWeight τ ∘ orderPerm τ) :=
  (opsFlattenedWeight_comp_orderPerm_antitone τ).strictAnti_of_injective
    (hreg.comp (orderPerm τ).injective)

/-- Evaluating `opsFlattenedWeight τ` at `finProdFinEquiv (i, j)` via `orderPerm τ` and
`orderMatrix τ` recovers `opsWeightMatrix τ i j`. -/
theorem opsFlattenedWeight_orderPerm_orderMatrix (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i : Fin n₁)
    (j : Fin n₂) :
    opsFlattenedWeight τ (orderPerm τ (orderMatrix τ i j)) = opsWeightMatrix τ i j := by
  rw [orderPerm_orderMatrix, opsFlattenedWeight_finProdFinEquiv, opsWeightMatrix_apply]

/-- For a dominant, $G$-regular, and $\hat{G}$-regular cocharacter pair $\tau$, `orderMatrix τ` is
strictly increasing in the row index. -/
theorem orderMatrix_strictMono_row {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} (hdom : IsDominantOPS τ)
    (hreg : IsRegularOPS τ) (hghat : IsGHatRegularOPS τ) (j : Fin n₂) {i₁ i₂ : Fin n₁}
    (hi : i₁ < i₂) :
    orderMatrix τ i₁ j < orderMatrix τ i₂ j := by
  rcases isDominantOPS_and_isRegularOPS_iff.mp ⟨hdom, hreg⟩ with ⟨hx, -⟩
  have hlt : opsWeightMatrix τ i₂ j < opsWeightMatrix τ i₁ j := by
    rw [opsWeightMatrix_apply, opsWeightMatrix_apply]
    exact add_lt_add_left (hx hi) (τ.2 j)
  rw [← opsFlattenedWeight_orderPerm_orderMatrix τ i₂ j,
    ← opsFlattenedWeight_orderPerm_orderMatrix τ i₁ j] at hlt
  exact hghat.opsFlattenedWeight_comp_orderPerm_strictAnti.lt_iff_gt.mp hlt

/-- For a dominant, $G$-regular, and $\hat{G}$-regular cocharacter pair $\tau$, `orderMatrix τ` is
strictly increasing in the column index. -/
theorem orderMatrix_strictMono_col {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)} (hdom : IsDominantOPS τ)
    (hreg : IsRegularOPS τ) (hghat : IsGHatRegularOPS τ) (i : Fin n₁) {j₁ j₂ : Fin n₂}
    (hj : j₁ < j₂) :
    orderMatrix τ i j₁ < orderMatrix τ i j₂ := by
  rcases isDominantOPS_and_isRegularOPS_iff.mp ⟨hdom, hreg⟩ with ⟨-, hy⟩
  have hlt : opsWeightMatrix τ i j₂ < opsWeightMatrix τ i j₁ := by
    rw [opsWeightMatrix_apply, opsWeightMatrix_apply]
    exact add_lt_add_right (hy hj) (τ.1 i)
  rw [← opsFlattenedWeight_orderPerm_orderMatrix τ i j₂,
    ← opsFlattenedWeight_orderPerm_orderMatrix τ i j₁] at hlt
  exact hghat.opsFlattenedWeight_comp_orderPerm_strictAnti.lt_iff_gt.mp hlt

/-- Strict inequality $\Omega(\tau)_{i_0, j_0} < \Omega(\tau)_{i_1, j_1}$ implies either strict
decrease of additive weights $\tau_1(i_1) + \tau_2(j_1) < \tau_1(i_0) + \tau_2(j_0)$ or equality of
weights with $j_0 + n_2 i_0 < j_1 + n_2 i_1$. -/
theorem orderMatrix_lt_imp_weight_or_lex (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) (i₀ i₁ : Fin n₁)
    (j₀ j₁ : Fin n₂) (h : orderMatrix τ i₀ j₀ < orderMatrix τ i₁ j₁) :
    τ.1 i₁ + τ.2 j₁ < τ.1 i₀ + τ.2 j₀ ∨
      (τ.1 i₁ + τ.2 j₁ = τ.1 i₀ + τ.2 j₀ ∧ j₀.val + n₂ * i₀.val < j₁.val + n₂ * i₁.val) := by
  let f : Fin (n₁ * n₂) → ℤᵒᵈ := fun k ↦ OrderDual.toDual (opsFlattenedWeight τ k)
  have h1 :
      Tuple.graphEquiv₂ f ((Tuple.sort f).symm (finProdFinEquiv (i₀, j₀))) <
        Tuple.graphEquiv₂ f ((Tuple.sort f).symm (finProdFinEquiv (i₁, j₁))) :=
    (Tuple.graphEquiv₂ f).lt_iff_lt.mpr h
  rw [Tuple.graphEquiv₂_apply, Equiv.apply_symm_apply, Tuple.graphEquiv₂_apply,
    Equiv.apply_symm_apply] at h1
  have h1' :
      toLex (f (finProdFinEquiv (i₀, j₀)), finProdFinEquiv (i₀, j₀)) <
        toLex (f (finProdFinEquiv (i₁, j₁)), finProdFinEquiv (i₁, j₁)) := h1
  rw [Prod.Lex.toLex_lt_toLex] at h1'
  simp only [f, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq,
    opsFlattenedWeight_finProdFinEquiv, Fin.lt_def] at h1'
  have hl0 : (finProdFinEquiv (i₀, j₀)).val = j₀.val + n₂ * i₀.val := rfl
  have hl1 : (finProdFinEquiv (i₁, j₁)).val = j₁.val + n₂ * i₁.val := rfl
  rw [hl0, hl1] at h1'
  omega

/-- The finite set $\hat{\Phi}^-(\tau)$ of ambient pairs $(k, l) \in \mathrm{Fin}(n_1 n_2)^2$ on
which the flattened weight increases ($m(\tau)(k) < m(\tau)(l)$). -/
@[expose]
def negRootsOfOPS (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) : Finset (Fin (n₁ * n₂) × Fin (n₁ * n₂)) :=
  Finset.univ.filter (fun r ↦ opsFlattenedWeight τ r.1 < opsFlattenedWeight τ r.2)

/-- Definitional unfolding of `LieAlgebra.negRootsOfOPS`. -/
theorem negRootsOfOPS_def (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    negRootsOfOPS τ =
      Finset.univ.filter (fun r ↦ opsFlattenedWeight τ r.1 < opsFlattenedWeight τ r.2) :=
  rfl

/-- Membership characterization for `LieAlgebra.negRootsOfOPS`. -/
@[simp, grind =]
theorem mem_negRootsOfOPS_iff (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (r : Fin (n₁ * n₂) × Fin (n₁ * n₂)) :
    r ∈ negRootsOfOPS τ ↔ opsFlattenedWeight τ r.1 < opsFlattenedWeight τ r.2 := by
  simp [negRootsOfOPS_def]

/-- When $\tau$ satisfies `IsGHatRegularOPS`, the $\tau$-negative ambient root set `negRootsOfOPS τ`
equals the image of `Equiv.Perm.negRootA (n₁ * n₂)` under `Equiv.Perm.permActRoot (orderPerm τ)`. -/
theorem IsGHatRegularOPS.negRootsOfOPS_eq_image_orderPerm {τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)}
    (hreg : IsGHatRegularOPS τ) :
    negRootsOfOPS τ =
      (Equiv.Perm.negRootA (n₁ * n₂)).image (Equiv.Perm.permActRoot (orderPerm τ)) := by
  have hstrict := hreg.opsFlattenedWeight_comp_orderPerm_strictAnti
  ext ⟨k, l⟩
  simp only [mem_negRootsOfOPS_iff, Finset.mem_image, Equiv.Perm.mem_negRootA, Prod.exists,
    Equiv.Perm.permActRoot_mk, Prod.mk.injEq]
  constructor
  · intro hkl
    set p₁ := finProdFinEquiv.symm k
    set p₂ := finProdFinEquiv.symm l
    have hk : orderPerm τ (orderMatrix τ p₁.1 p₁.2) = k :=
      (orderPerm_apply_of_orderMatrix_eq rfl).trans (finProdFinEquiv.apply_symm_apply k)
    have hl : orderPerm τ (orderMatrix τ p₂.1 p₂.2) = l :=
      (orderPerm_apply_of_orderMatrix_eq rfl).trans (finProdFinEquiv.apply_symm_apply l)
    refine ⟨orderMatrix τ p₁.1 p₁.2, orderMatrix τ p₂.1 p₂.2, ?_, hk, hl⟩
    by_contra! hle
    have hge :
        (opsFlattenedWeight τ ∘ orderPerm τ) (orderMatrix τ p₂.1 p₂.2) ≤
          (opsFlattenedWeight τ ∘ orderPerm τ) (orderMatrix τ p₁.1 p₁.2) :=
      (opsFlattenedWeight_comp_orderPerm_antitone τ) hle
    simp only [Function.comp_apply, hk, hl] at hge
    omega
  · rintro ⟨a, b, hba, rfl, rfl⟩
    exact hstrict hba

/-- In rank $n_1 = n_2 = 2$, there exists a cocharacter pair in `(Fin 2 → ℤ) × (Fin 2 → ℤ)`
satisfying `IsDominantOPS`, `IsRegularOPS`, and `IsGHatRegularOPS` simultaneously. -/
theorem exists_dominant_regular_ghatRegular_ops_two_two :
    ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), IsDominantOPS τ ∧ IsRegularOPS τ ∧ IsGHatRegularOPS τ := by
  refine ⟨(![3, 0], ![1, 0]), ?_, ?_, ?_⟩
  · constructor <;> (intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide)
  · constructor <;> (intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- In rank $n_1 = n_2 = 2$, there exists a cocharacter pair in `(Fin 2 → ℤ) × (Fin 2 → ℤ)` that
fails `IsDominantOPS`. -/
theorem exists_not_isDominantOPS_two_two :
    ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), ¬ IsDominantOPS τ := by
  refine ⟨(![0, 1], ![0, 0]), fun h ↦ ?_⟩
  have hle : (![0, 1] : Fin 2 → ℤ) 1 ≤ (![0, 1] : Fin 2 → ℤ) 0 := @h.1 0 1 (by decide)
  revert hle
  decide

/-- In rank $n_1 = n_2 = 2$, there exists a cocharacter pair in `(Fin 2 → ℤ) × (Fin 2 → ℤ)` that
fails `IsRegularOPS`. -/
theorem exists_not_isRegularOPS_two_two :
    ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), ¬ IsRegularOPS τ := by
  refine ⟨(![0, 0], ![0, 0]), fun h ↦ ?_⟩
  have h01 : (0 : Fin 2) = 1 := h.1 rfl
  revert h01
  decide

/-- In rank $n_1 = n_2 = 2$, there exists a cocharacter pair in `(Fin 2 → ℤ) × (Fin 2 → ℤ)` that
fails `IsGHatRegularOPS`. -/
theorem exists_not_isGHatRegularOPS_two_two :
    ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), ¬ IsGHatRegularOPS τ := by
  refine ⟨(![1, 0], ![1, 0]), fun h ↦ ?_⟩
  have h12 : (1 : Fin 4) = 2 := h (by decide)
  revert h12
  decide

/-- In rank $n_1 = n_2 = 2$, `IsDominantOPS` holds on a $G$-regular cocharacter pair. -/
theorem exists_isDominantOPS_two_two :
    ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), IsRegularOPS τ ∧ IsDominantOPS τ :=
  let ⟨τ, hdom, hreg, _⟩ := exists_dominant_regular_ghatRegular_ops_two_two
  ⟨τ, hreg, hdom⟩

/-- In rank $n_1 = n_2 = 2$, `IsRegularOPS` is satisfiable. -/
theorem exists_isRegularOPS_two_two : ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), IsRegularOPS τ :=
  let ⟨τ, _, hreg, _⟩ := exists_dominant_regular_ghatRegular_ops_two_two
  ⟨τ, hreg⟩

/-- In rank $n_1 = n_2 = 2$, `IsGHatRegularOPS` is satisfiable. -/
theorem exists_isGHatRegularOPS_two_two : ∃ τ : (Fin 2 → ℤ) × (Fin 2 → ℤ), IsGHatRegularOPS τ :=
  let ⟨τ, _, _, hghat⟩ := exists_dominant_regular_ghatRegular_ops_two_two
  ⟨τ, hghat⟩

end OneParameterSubgroups

end LieAlgebra
