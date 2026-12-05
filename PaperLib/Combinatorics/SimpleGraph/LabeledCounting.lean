module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Labeled Induced-Subgraph Counting, One-Vertex Extensions, and Degree Bounds

Theory of exact labeled induced-subgraph counts `N_F(G)` and automorphism counts
`|Aut(F)|` of finite simple graphs, one-vertex extensions and strongly regular extension identities,
degree-based and connected spanning-tree upper bounds, common-neighbor falling-factorial moments
and integer quartic inequalities, and pair-kernel double counting.

## Main declarations

* `intFallingFactorial`, `intFallingFactorial_natCast`, `int_quartic_nonneg`,
  `int_quartic_eq_fallingFactorial`.
* `SimpleGraph.indEmbFinset`, `SimpleGraph.indEmbCount`, `SimpleGraph.indEmbFinsetEquiv`,
  `SimpleGraph.autFinset`, `SimpleGraph.autCount`, `SimpleGraph.autFinsetEquiv`,
  `SimpleGraph.Iso.indEmbCount_left`, `SimpleGraph.Iso.indEmbCount_right`,
  `SimpleGraph.Iso.autCount_eq`, `SimpleGraph.indEmbCount_fin_zero`,
  `SimpleGraph.indEmbCount_fin_one`, `SimpleGraph.indEmbCount_top_fin_two`,
  `SimpleGraph.indEmbCount_bot_fin_two`, `SimpleGraph.indEmbCount_top_fin_three`.
* `SimpleGraph.indEmbCount_eq_autCount_mul_card_induced`,
  `SimpleGraph.sum_indEmbCount_div_autCount_eq_choose`,
  `SimpleGraph.sum_indEmbCount_div_autCount_eq_choose_field`.
* `SimpleGraph.oneVertexExt`, `SimpleGraph.oneVertexExtCastSucc`, `SimpleGraph.adjProfile`,
  `SimpleGraph.sum_indEmbCount_oneVertexExt_eq`, `SimpleGraph.srgExtFactor`,
  `SimpleGraph.srgExtFactor_mul_indEmbCount`, `SimpleGraph.srgExtFactor_toNat_mul_indEmbCount`.
* `SimpleGraph.indEmbCount_le_descFactorial`, `SimpleGraph.indEmbCount_le_mul_of_split`,
  `SimpleGraph.indEmbCount_le_card_mul_pow_of_connected`.
* `SimpleGraph.conePatternExt`, `SimpleGraph.commonApexCount`,
  `SimpleGraph.sum_commonApexCount_descFactorial`,
  `SimpleGraph.sum_commonApexCount_quartic_nonneg`.
* `SimpleGraph.profilePairSum`, `SimpleGraph.profilePairSum_eq_oneVertexExt`,
  `SimpleGraph.pairKernelCoeff`, `SimpleGraph.profilePairSum_eq_sum_pairKernelCoeff`.
* Concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`.
-/

@[expose] public section

open Finset Function

/-! ### Integer Falling Factorials and Quartic Positivity -/

/-- The falling factorial `t (t - 1) ⋯ (t - k + 1)` for `t : ℤ` and `k : ℕ`. -/
def intFallingFactorial (t : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (t - k) * intFallingFactorial t k

theorem intFallingFactorial_def (t : ℤ) (k : ℕ) :
    intFallingFactorial t k = ∏ i ∈ Finset.range k, (t - i) := by
  induction k with
  | zero => simp [intFallingFactorial]
  | succ k ih => rw [intFallingFactorial, ih, Finset.prod_range_succ, mul_comm]

@[simp, grind =] theorem intFallingFactorial_zero (t : ℤ) : intFallingFactorial t 0 = 1 := rfl

@[simp, grind =] theorem intFallingFactorial_succ (t : ℤ) (k : ℕ) :
    intFallingFactorial t (k + 1) = (t - k) * intFallingFactorial t k := rfl

/-- For `n : ℕ`, `intFallingFactorial (n : ℤ) k = (n.descFactorial k : ℤ)`. -/
@[simp, norm_cast] theorem intFallingFactorial_natCast (n k : ℕ) :
    intFallingFactorial (n : ℤ) k = (n.descFactorial k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [intFallingFactorial_succ, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      simp [Nat.sub_eq_zero_of_le hlt.le, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

/-- For all integers `a, b, t`, `(t - a)(t - a - 1)(t - b)(t - b - 1) ≥ 0`. -/
theorem int_quartic_nonneg (a b t : ℤ) :
    0 ≤ (t - a) * (t - a - 1) * (t - b) * (t - b - 1) := by
  have hp (c : ℤ) : 0 ≤ (t - c) * (t - c - 1) := by
    by_cases h : c < t
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simpa only [mul_assoc] using mul_nonneg (hp a) (hp b)

/-- Explicit expansion of `(t - a)(t - a - 1)(t - b)(t - b - 1)` in the falling-factorial basis. -/
theorem int_quartic_eq_fallingFactorial (a b t : ℤ) :
    (t - a) * (t - a - 1) * (t - b) * (t - b - 1) =
      intFallingFactorial t 4 + (4 - 2 * a - 2 * b) * intFallingFactorial t 3
      + (a ^ 2 + b ^ 2 + 4 * a * b - 3 * a - 3 * b + 2) * intFallingFactorial t 2
      - 2 * a * b * (a + b) * intFallingFactorial t 1
      + a * (a + 1) * b * (b + 1) * intFallingFactorial t 0 := by
  simp only [intFallingFactorial]; ring

namespace SimpleGraph

/-! ### Labeled Induced-Embedding Counts and Automorphism Counts -/

section LabeledCounts

section IndEmbAPI
variable {U V : Type*} [Fintype U] [Fintype V]
variable (F : SimpleGraph U) (G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]

/-- The finset of vertex embeddings `U ↪ V` preserving and reflecting adjacency from `F` to `G`. -/
noncomputable def indEmbFinset : Finset (U ↪ V) :=
  Finset.univ.filter (fun f ↦ ∀ i j, F.Adj i j ↔ G.Adj (f i) (f j))

theorem indEmbFinset_def :
    F.indEmbFinset G = Finset.univ.filter (fun f ↦ ∀ i j, F.Adj i j ↔ G.Adj (f i) (f j)) := rfl

@[simp, grind =] theorem mem_indEmbFinset (f : U ↪ V) :
    f ∈ F.indEmbFinset G ↔ ∀ i j, F.Adj i j ↔ G.Adj (f i) (f j) := by simp [indEmbFinset]

/-- The number `N_F(G)` of labeled induced embeddings of `F` into `G`. -/
noncomputable def indEmbCount : ℕ := (F.indEmbFinset G).card

theorem indEmbCount_def : F.indEmbCount G = (F.indEmbFinset G).card := rfl

/-- Canonical bijection between `F.indEmbFinset G` and `F ↪g G`. -/
noncomputable def indEmbFinsetEquiv : F.indEmbFinset G ≃ (F ↪g G) where
  toFun f := ⟨f.1, fun {i j} ↦ ((mem_indEmbFinset F G f.1).mp f.2 i j).symm⟩
  invFun φ := ⟨φ.toEmbedding, (mem_indEmbFinset F G φ.toEmbedding).mpr fun i j ↦ φ.map_adj_iff.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by ext x; rfl

@[simp] theorem indEmbFinsetEquiv_apply (f : F.indEmbFinset G) (u : U) :
    F.indEmbFinsetEquiv G f u = f.1 u := rfl

@[simp] theorem indEmbFinsetEquiv_symm_apply (φ : F ↪g G) (u : U) :
    ((F.indEmbFinsetEquiv G).symm φ).1 u = φ u := rfl

/-- `F.indEmbCount G = Nat.card (F ↪g G)`. -/
theorem indEmbCount_eq_natCard : F.indEmbCount G = Nat.card (F ↪g G) := by
  rw [indEmbCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (F.indEmbFinsetEquiv G)

/-- Falling-factorial upper bound `N_F(G) ≤ (Fintype.card V).descFactorial (Fintype.card U)`. -/
theorem indEmbCount_le_descFactorial :
    F.indEmbCount G ≤ (Fintype.card V).descFactorial (Fintype.card U) := by
  rw [indEmbCount_def, ← Fintype.card_embedding_eq, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end IndEmbAPI

/-- `indEmbCount` is independent of the choice of `DecidableRel` instances. -/
theorem indEmbCount_congr_decidable {U V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph U) (G : SimpleGraph V) (d₁ d₂ : DecidableRel F.Adj)
    (e₁ e₂ : DecidableRel G.Adj) :
    @indEmbCount U V _ _ F G d₁ e₁ = @indEmbCount U V _ _ F G d₂ e₂ := by
  rw [@indEmbCount_eq_natCard U V _ _ F G d₁ e₁, @indEmbCount_eq_natCard U V _ _ F G d₂ e₂]

section AutAPI
variable {U : Type*} [Fintype U] [DecidableEq U] (F : SimpleGraph U) [DecidableRel F.Adj]

/-- The finset of permutations of `U` that are automorphisms of `F`. -/
def autFinset : Finset (Equiv.Perm U) :=
  Finset.univ.filter (fun σ ↦ ∀ i j, F.Adj i j ↔ F.Adj (σ i) (σ j))

theorem autFinset_def :
    F.autFinset = Finset.univ.filter (fun σ ↦ ∀ i j, F.Adj i j ↔ F.Adj (σ i) (σ j)) := rfl

@[simp, grind =] theorem mem_autFinset (σ : Equiv.Perm U) :
    σ ∈ F.autFinset ↔ ∀ i j, F.Adj i j ↔ F.Adj (σ i) (σ j) := by simp [autFinset]

/-- The automorphism count `|Aut(F)|` of a finite simple graph `F`. -/
def autCount : ℕ := F.autFinset.card

theorem autCount_def : F.autCount = F.autFinset.card := rfl

/-- Canonical bijection between `F.autFinset` and `F ≃g F`. -/
def autFinsetEquiv : F.autFinset ≃ (F ≃g F) where
  toFun σ := ⟨σ.1, fun {i j} ↦ ((mem_autFinset F σ.1).mp σ.2 i j).symm⟩
  invFun φ := ⟨φ.toEquiv, (mem_autFinset F φ.toEquiv).mpr fun i j ↦ φ.map_adj_iff.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by ext x; rfl

@[simp] theorem autFinsetEquiv_apply (σ : F.autFinset) (u : U) : F.autFinsetEquiv σ u = σ.1 u := rfl

@[simp] theorem autFinsetEquiv_symm_apply (φ : F ≃g F) (u : U) :
    ((F.autFinsetEquiv).symm φ).1 u = φ u := rfl

/-- `F.autCount = Nat.card (F ≃g F)`. -/
theorem autCount_eq_natCard : F.autCount = Nat.card (F ≃g F) := by
  rw [autCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr F.autFinsetEquiv

/-- Every finite simple graph has at least one automorphism (the identity). -/
theorem autCount_pos : 0 < F.autCount := by
  rw [autCount_def, Finset.card_pos]
  exact ⟨Equiv.refl U, (mem_autFinset F _).mpr fun _ _ ↦ Iff.rfl⟩

end AutAPI

variable {U V W : Type*}

/-- Isomorphic pattern graphs have equal labeled induced-embedding counts into any host `G`. -/
theorem Iso.indEmbCount_left [Fintype U] [Fintype V] [Fintype W]
    {F₁ : SimpleGraph U} {F₂ : SimpleGraph V} (e : F₁ ≃g F₂) (G : SimpleGraph W)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel G.Adj] :
    F₁.indEmbCount G = F₂.indEmbCount G := by
  rw [indEmbCount_eq_natCard, indEmbCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun φ ↦ φ.comp e.symm.toEmbedding, invFun := fun ψ ↦ ψ.comp e.toEmbedding
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp }

/-- A pattern graph has equal labeled induced-embedding counts into isomorphic host graphs. -/
theorem Iso.indEmbCount_right [Fintype U] [Fintype V] [Fintype W]
    (F : SimpleGraph U) {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    [DecidableRel F.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    F.indEmbCount G₁ = F.indEmbCount G₂ := by
  rw [indEmbCount_eq_natCard, indEmbCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun φ ↦ e.toEmbedding.comp φ, invFun := fun ψ ↦ e.symm.toEmbedding.comp ψ
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp }

/-- Isomorphic finite simple graphs have equal automorphism counts. -/
theorem Iso.autCount_eq [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {F₁ : SimpleGraph U} {F₂ : SimpleGraph V} (e : F₁ ≃g F₂)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] : F₁.autCount = F₂.autCount := by
  rw [autCount_eq_natCard, autCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun σ ↦ (e.comp σ).comp e.symm, invFun := fun τ ↦ (e.symm.comp τ).comp e
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp }

/-- Any graph on `Fin 0` has `1` labeled induced embedding into any finite graph `G`. -/
theorem indEmbCount_fin_zero [Fintype V] (F : SimpleGraph (Fin 0)) (G : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel G.Adj] : F.indEmbCount G = 1 := by
  have h : F.indEmbFinset G = Finset.univ := by
    ext f; simp only [mem_indEmbFinset, Finset.mem_univ, iff_true]; exact fun i ↦ Fin.elim0 i
  rw [indEmbCount_def, h, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_zero]

/-- Any graph on `Fin 1` has `Fintype.card V` labeled induced embeddings into `G`. -/
theorem indEmbCount_fin_one [Fintype V] (F : SimpleGraph (Fin 1)) (G : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel G.Adj] : F.indEmbCount G = Fintype.card V := by
  have h : F.indEmbFinset G = Finset.univ := by
    ext f; simp only [mem_indEmbFinset, Finset.mem_univ, iff_true]
    intro i j; cases Subsingleton.elim i j; simp [SimpleGraph.irrefl]
  rw [indEmbCount_def, h, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_one]

/-- In a `k`-regular graph on `v` vertices, `N_{K₂}(G) = v * k`. -/
theorem indEmbCount_top_fin_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hv : Fintype.card V = v) (hreg : G.IsRegularOfDegree k) :
    (⊤ : SimpleGraph (Fin 2)).indEmbCount G = v * k := by
  rw [indEmbCount_eq_natCard]
  let e : ((⊤ : SimpleGraph (Fin 2)) ↪g G) ≃ Σ x : V, G.neighborFinset x :=
    { toFun := fun φ ↦ ⟨φ 0, ⟨φ 1, (mem_neighborFinset G _ _).mpr (φ.map_adj_iff.mpr (by decide))⟩⟩
      invFun := fun p ↦
        have ha : G.Adj p.1 p.2.1 := (mem_neighborFinset G _ _).mp p.2.2
        let f : Fin 2 → V := fun i ↦ if i = 0 then p.1 else p.2.1
        ⟨⟨f, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, ha.ne, ha.ne']⟩,
          fun {i j} ↦ by
            fin_cases i <;> fin_cases j
            · exact iff_of_false (G.loopless.irrefl _) (by decide)
            · exact iff_of_true ha (by decide)
            · exact iff_of_true ha.symm (by decide)
            · exact iff_of_false (G.loopless.irrefl _) (by decide)⟩
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq]; simp [hv]

/-- In a `k`-regular graph on `v` vertices, `N_{K₂ᶜ}(G) = v * (v - 1 - k)`. -/
theorem indEmbCount_bot_fin_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hv : Fintype.card V = v) (hreg : G.IsRegularOfDegree k) :
    (⊥ : SimpleGraph (Fin 2)).indEmbCount G = v * (v - 1 - k) := by
  classical
  rw [indEmbCount_eq_natCard]
  let e : ((⊥ : SimpleGraph (Fin 2)) ↪g G) ≃ ((⊤ : SimpleGraph (Fin 2)) ↪g Gᶜ) :=
    { toFun := fun φ ↦ ⟨φ.toEmbedding, fun {i j} ↦ by
        simp only [compl_adj, top_adj]; constructor
        · intro ⟨hne, _⟩; exact φ.injective.ne_iff.mp hne
        · intro hne; exact ⟨φ.injective.ne hne, fun ha ↦ by simpa using φ.map_adj_iff.mp ha⟩⟩
      invFun := fun ψ ↦ ⟨ψ.toEmbedding, fun {i j} ↦ by
        have h := ψ.map_adj_iff (v := i) (w := j)
        simp only [compl_adj, top_adj, bot_adj, iff_false] at h ⊢
        intro hadj; exact (h.mpr (ψ.injective.ne_iff.mp hadj.ne)).2 hadj⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrc : Gᶜ.IsRegularOfDegree (v - 1 - k) := hv ▸ hreg.compl
  rw [Nat.card_congr e, ← indEmbCount_eq_natCard, indEmbCount_top_fin_two hv hrc]

/-- In a strongly regular graph with parameters `(v, k, lam, mu)`, `N_{K₃}(G) = v * k * lam`. -/
theorem indEmbCount_top_fin_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hSRG : G.IsSRGWith v k lam mu) :
    (⊤ : SimpleGraph (Fin 3)).indEmbCount G = v * k * lam := by
  classical
  rw [indEmbCount_eq_natCard]
  let mkTri : (Σ x : V, Σ y : G.neighborFinset x, G.commonNeighbors x y.1) →
      ((⊤ : SimpleGraph (Fin 3)) ↪g G) := fun ⟨x, ⟨y, hy⟩, ⟨z, hxz, hyz⟩⟩ ↦
    have hxy : G.Adj x y := (mem_neighborFinset G _ _).mp hy
    have hxz' : G.Adj x z := hxz; have hyz' : G.Adj y z := hyz
    let f : Fin 3 → V := fun i ↦ if i = 0 then x else if i = 1 then y else z
    ⟨⟨f, fun i j h ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [f, hxy.ne, hxy.ne', hxz'.ne, hxz'.ne', hyz'.ne, hyz'.ne']⟩,
      fun {i j} ↦ by
        fin_cases i <;> fin_cases j
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hxy (by decide)
        · exact iff_of_true hxz' (by decide)
        · exact iff_of_true hxy.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hyz' (by decide)
        · exact iff_of_true hxz'.symm (by decide)
        · exact iff_of_true hyz'.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)⟩
  let e : ((⊤ : SimpleGraph (Fin 3)) ↪g G) ≃
      Σ x : V, Σ y : G.neighborFinset x, G.commonNeighbors x y.1 :=
    { toFun := fun φ ↦
        ⟨φ 0, ⟨φ 1, (mem_neighborFinset G _ _).mpr (φ.map_adj_iff.mpr (by decide))⟩,
          ⟨φ 2, ⟨φ.map_adj_iff.mpr (by decide), φ.map_adj_iff.mpr (by decide)⟩⟩⟩
      invFun := mkTri, left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma,
    show ∀ (x : V) (y : G.neighborFinset x), Fintype.card (G.commonNeighbors x y.1) = lam from
      fun x y ↦ hSRG.of_adj x y.1 ((mem_neighborFinset G _ _).mp y.2),
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, G.card_neighborFinset_eq_degree,
    hSRG.regular.degree_eq, smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hSRG.card]; ring

/-- Each `|U|`-element subset `S ⊆ V` with `G[S] ≅ F` contributes `F.autCount` embeddings. -/
theorem indEmbCount_eq_autCount_mul_card_induced [Fintype U] [Fintype V] [DecidableEq U]
    (F : SimpleGraph U) (G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    [DecidablePred fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V))] :
    F.indEmbCount G = F.autCount *
      (((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
        (fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V)))).card := by
  classical
  let img (φ : F ↪g G) : Finset V := Finset.univ.map φ.toEmbedding
  let targets := ((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
    (fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V)))
  have himg (φ : F ↪g G) : img φ ∈ targets := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by simp [img]⟩, ?_⟩
    have hr (v : V) : v ∈ Set.range φ ↔ v ∈ (img φ : Set V) := by simp [img]
    exact ⟨φ.isoInduceRange.trans
      { toFun := fun x ↦ ⟨x.1, (hr x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hr x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }⟩
  have hfib (S : targets) : Nonempty ({φ : F ↪g G // img φ = S.1} ≃ (F ≃g F)) := by
    obtain ⟨eS⟩ := (Finset.mem_filter.mp S.2).2
    let inv (σ : F ≃g F) : {φ : F ↪g G // img φ = S.1} :=
      ⟨(Embedding.induce (S.1 : Set V)).comp (eS.comp σ).toEmbedding, by
        ext v; simp only [img, Finset.mem_map, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, Embedding.coe_comp, comp_apply, Embedding.comap_apply,
          Function.Embedding.coe_subtype, RelIso.coe_toRelEmbedding, Iso.coe_comp]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eS (σ u)).2, fun hv ↦ ⟨σ.symm (eS.symm ⟨v, hv⟩), by simp⟩⟩⟩
    refine ⟨(Equiv.ofBijective inv ⟨fun σ₁ σ₂ h ↦ by
      ext u; exact eS.injective (Subtype.ext (by
        simpa [inv] using DFunLike.congr_fun (congrArg Subtype.val h) u)),
      fun ⟨φ, hφ⟩ ↦ ?_⟩).symm⟩
    have hm (x : (S.1 : Set V)) : x.1 ∈ img φ := hφ.symm ▸ x.2
    let eφ : F ≃g G.induce (S.1 : Set V) :=
      { toFun := fun u ↦ ⟨φ u, hφ ▸ Finset.mem_map_of_mem _ (Finset.mem_univ u)⟩
        invFun := fun x ↦ (Finset.mem_map.mp (hm x)).choose
        left_inv := fun u ↦ φ.injective (Finset.mem_map.mp (hm ⟨φ u, _⟩)).choose_spec.2
        right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp (hm x)).choose_spec.2
        map_rel_iff' := fun {i j} ↦ φ.map_adj_iff }
    refine ⟨eS.symm.comp eφ, Subtype.ext ?_⟩
    ext u; change (eS (eS.symm (eφ u))).1 = φ u; rw [RelIso.apply_symm_apply]; rfl
  rw [indEmbCount_eq_natCard, autCount_eq_natCard]
  let hpart : (F ↪g G) ≃ Σ S : targets, {φ : F ↪g G // img φ = S.1} :=
    { toFun := fun φ ↦ ⟨⟨img φ, himg φ⟩, ⟨φ, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hφ⟩⟩ ↦ by refine Sigma.ext (Subtype.ext hφ) ?_; cases hφ; rfl }
  rw [Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hc (S : targets) : Fintype.card {φ : F ↪g G // img φ = S.1} = Nat.card (F ≃g F) := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr (hfib S).some
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  exact congrArg (Nat.card (F ≃g F) * ·) (congrArg Finset.card (by ext S; simp [targets]))

private lemma powersetCard_eq_biUnion_iso [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℕ} (reps : Finset (SimpleGraph (Fin t)))
    [∀ F : SimpleGraph (Fin t),
      DecidablePred fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V))]
    (hcover : ∀ H : SimpleGraph (Fin t), ∃ F ∈ reps, Nonempty (H ≃g F)) :
    (Finset.univ : Finset V).powersetCard t =
      reps.biUnion (fun F ↦ ((Finset.univ : Finset V).powersetCard t).filter
        (fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V)))) := by
  ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun hS ↦ ?_, fun ⟨_, _, hS, _⟩ ↦ hS⟩
  have hcard : Fintype.card (S : Set V) = t := by
    simpa [Fintype.card_coe] using (Finset.mem_powersetCard.mp hS).2
  obtain ⟨F, hF, ⟨eHF⟩⟩ := hcover ((G.induce (S : Set V)).overFin hcard)
  exact ⟨F, hF, hS, ⟨eHF.symm.trans ((G.induce (S : Set V)).overFinIso hcard).symm⟩⟩

/-- Total-count identity in `ℕ`: over any pairwise non-isomorphic transversal `reps` on `Fin t`,
`∑ F ∈ reps, F.indEmbCount G / F.autCount = (Fintype.card V).choose t`. -/
theorem sum_indEmbCount_div_autCount_eq_choose [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (reps : Finset (SimpleGraph (Fin t))) [∀ F : SimpleGraph (Fin t), DecidableRel F.Adj]
    (hcover : ∀ H : SimpleGraph (Fin t), ∃ F ∈ reps, Nonempty (H ≃g F))
    (hpair : ∀ F₁ ∈ reps, ∀ F₂ ∈ reps, Nonempty (F₁ ≃g F₂) → F₁ = F₂) :
    ∑ F ∈ reps, F.indEmbCount G / F.autCount = (Fintype.card V).choose t := by
  classical
  have hterm (F : SimpleGraph (Fin t)) :
      F.indEmbCount G / F.autCount = (((Finset.univ : Finset V).powersetCard t).filter
        (fun S : Finset V ↦ Nonempty (F ≃g G.induce (S : Set V)))).card := by
    have h := indEmbCount_eq_autCount_mul_card_induced F G
    rw [Fintype.card_fin] at h; rw [h, Nat.mul_div_right _ F.autCount_pos]
  simp_rw [hterm]
  rw [← Finset.card_biUnion]
  · rw [← powersetCard_eq_biUnion_iso G reps hcover, Finset.card_powersetCard, Finset.card_univ]
  · intro F₁ hF₁ F₂ hF₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro S hS₁ hS₂
    exact hne (hpair F₁ hF₁ F₂ hF₂
      ⟨(Finset.mem_filter.mp hS₁).2.some.trans (Finset.mem_filter.mp hS₂).2.some.symm⟩)

/-- Field version of the total-count identity over any characteristic-zero field `K`. -/
theorem sum_indEmbCount_div_autCount_eq_choose_field {K : Type*} [Field K] [CharZero K]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (reps : Finset (SimpleGraph (Fin t))) [∀ F : SimpleGraph (Fin t), DecidableRel F.Adj]
    (hcover : ∀ H : SimpleGraph (Fin t), ∃ F ∈ reps, Nonempty (H ≃g F))
    (hpair : ∀ F₁ ∈ reps, ∀ F₂ ∈ reps, Nonempty (F₁ ≃g F₂) → F₁ = F₂) :
    ∑ F ∈ reps, (F.indEmbCount G : K) / (F.autCount : K) = ((Fintype.card V).choose t : K) := by
  classical
  have hterm (F : SimpleGraph (Fin t)) :
      (F.indEmbCount G : K) / (F.autCount : K) = ((F.indEmbCount G / F.autCount : ℕ) : K) := by
    have hdvd : F.autCount ∣ F.indEmbCount G := by
      rw [indEmbCount_eq_autCount_mul_card_induced]; exact dvd_mul_right _ _
    rw [div_eq_iff (Nat.cast_ne_zero.mpr F.autCount_pos.ne'), ← Nat.cast_mul,
      Nat.div_mul_cancel hdvd]
  simp_rw [hterm]
  rw [← Nat.cast_sum, sum_indEmbCount_div_autCount_eq_choose G reps hcover hpair]

end LabeledCounts

/-! ### One-Vertex Extensions and Strongly Regular Extension Identities -/

section OneVertexExtension

variable {V : Type*}

/-- One-vertex extension `H_B` on `Fin (h + 1)`: `Fin.last h` is adjacent to `castSucc i` iff
`i ∈ B`, and `H` is induced on `Fin.castSucc`. -/
def oneVertexExt {h : ℕ} (H : SimpleGraph (Fin h)) (B : Finset (Fin h)) :
    SimpleGraph (Fin (h + 1)) where
  Adj u v :=
    if hu : u.val < h then
      if hv : v.val < h then H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else ⟨u.val, hu⟩ ∈ B
    else if hv : v.val < h then ⟨v.val, hv⟩ ∈ B else False
  symm.symm u v := by split_ifs <;> simp [SimpleGraph.adj_comm]
  loopless.irrefl u := by split_ifs <;> simp

instance instDecidableRelOneVertexExt {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (B : Finset (Fin h)) : DecidableRel (H.oneVertexExt B).Adj := fun u v ↦ by
  dsimp only [oneVertexExt]; infer_instance

@[simp, grind =] theorem oneVertexExt_adj_castSucc_castSucc {h : ℕ} (H : SimpleGraph (Fin h))
    (B : Finset (Fin h)) (i j : Fin h) :
    (H.oneVertexExt B).Adj (Fin.castSucc i) (Fin.castSucc j) ↔ H.Adj i j := by simp [oneVertexExt]

@[simp, grind =] theorem oneVertexExt_adj_castSucc_last {h : ℕ} (H : SimpleGraph (Fin h))
    (B : Finset (Fin h)) (i : Fin h) :
    (H.oneVertexExt B).Adj (Fin.castSucc i) (Fin.last h) ↔ i ∈ B := by simp [oneVertexExt]

@[simp, grind =] theorem oneVertexExt_adj_last_castSucc {h : ℕ} (H : SimpleGraph (Fin h))
    (B : Finset (Fin h)) (i : Fin h) :
    (H.oneVertexExt B).Adj (Fin.last h) (Fin.castSucc i) ↔ i ∈ B := by simp [oneVertexExt]

/-- The newly adjoined apex vertex is not adjacent to itself. -/
theorem oneVertexExt_adj_last_last {h : ℕ} (H : SimpleGraph (Fin h)) (B : Finset (Fin h)) :
    ¬ (H.oneVertexExt B).Adj (Fin.last h) (Fin.last h) := by simp [oneVertexExt]

/-- Canonical induced embedding `Fin.castSucc : H ↪g H.oneVertexExt B`. -/
def oneVertexExtCastSucc {h : ℕ} (H : SimpleGraph (Fin h)) (B : Finset (Fin h)) :
    H ↪g H.oneVertexExt B where
  toEmbedding := Fin.castSuccEmb
  map_rel_iff' := fun {i j} ↦ oneVertexExt_adj_castSucc_castSucc H B i j

@[simp, grind =] theorem oneVertexExtCastSucc_apply {h : ℕ} (H : SimpleGraph (Fin h))
    (B : Finset (Fin h)) (i : Fin h) : H.oneVertexExtCastSucc B i = Fin.castSucc i := rfl

/-- Adjacency profile `σ_φ(x) = {i ∈ Fin h | G.Adj x (φ i)}` of `x` relative to `φ : H ↪g G`. -/
def adjProfile (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℕ} {H : SimpleGraph (Fin h)}
    (φ : H ↪g G) (x : V) : Finset (Fin h) :=
  Finset.univ.filter (fun i ↦ G.Adj x (φ i))

theorem adjProfile_def (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℕ} {H : SimpleGraph (Fin h)}
    (φ : H ↪g G) (x : V) : G.adjProfile φ x = Finset.univ.filter (fun i ↦ G.Adj x (φ i)) := rfl

@[simp, grind =] theorem mem_adjProfile (G : SimpleGraph V) [DecidableRel G.Adj]
    {h : ℕ} {H : SimpleGraph (Fin h)} (φ : H ↪g G) (x : V) (i : Fin h) :
    i ∈ G.adjProfile φ x ↔ G.Adj x (φ i) := by simp [adjProfile]

private def extendEmbLast {h : ℕ} (φ : Fin h ↪ V) (x : V) (hx : x ∉ Set.range φ) :
    Fin (h + 1) ↪ V :=
  ⟨Fin.lastCases x (fun i ↦ φ i), fun u v ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v <;> intro huv
    · rfl
    · exact absurd ⟨j, by simpa using huv.symm⟩ hx
    · exact absurd ⟨i, by simpa using huv⟩ hx
    · exact congrArg Fin.castSucc (φ.injective (by simpa using huv))⟩

private lemma extendEmbLast_last {h : ℕ} (φ : Fin h ↪ V) (x : V) (hx : x ∉ Set.range φ) :
    extendEmbLast φ x hx (Fin.last h) = x := by
  change Fin.lastCases x (fun i ↦ φ i) (Fin.last h) = x; simp

private lemma extendEmbLast_castSucc {h : ℕ} (φ : Fin h ↪ V) (x : V) (hx : x ∉ Set.range φ)
    (i : Fin h) : extendEmbLast φ x hx (Fin.castSucc i) = φ i := by
  change Fin.lastCases x (fun j ↦ φ j) (Fin.castSucc i) = φ i; simp

private lemma extendEmbLast_mem_oneVertexExt [Fintype V] {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset (Fin h)}
    {φ : Fin h ↪ V} (hφ : φ ∈ H.indEmbFinset G) {x : V} (hx : x ∉ Set.range φ)
    (hprof : G.adjProfile (H.indEmbFinsetEquiv G ⟨φ, hφ⟩) x = B) :
    extendEmbLast φ x hx ∈ (H.oneVertexExt B).indEmbFinset G := by
  have hφ' := (mem_indEmbFinset _ _ _).mp hφ
  refine (mem_indEmbFinset _ _ _).mpr fun u v ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v
  · simp [extendEmbLast_last]
  · simp [extendEmbLast_last, extendEmbLast_castSucc, ← hprof]
  · simp [extendEmbLast_last, extendEmbLast_castSucc, ← hprof, SimpleGraph.adj_comm]
  · simpa [extendEmbLast_castSucc] using hφ' i j

private noncomputable def oneVertexExtEquiv [Fintype V] {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Fin h)) :
    (H.oneVertexExt B).indEmbFinset G ≃
      Σ φ : H.indEmbFinset G,
        {x : V // x ∉ Set.range φ.1 ∧ G.adjProfile (H.indEmbFinsetEquiv G φ) x = B} where
  toFun := fun ⟨ψ, hψ⟩ ↦
    have hψ' := (mem_indEmbFinset _ _ _).mp hψ
    let φ : Fin h ↪ V := Fin.castSuccEmb.trans ψ
    have hφ : φ ∈ H.indEmbFinset G := (mem_indEmbFinset _ _ _).mpr fun i j ↦ by
      simpa [φ] using hψ' (Fin.castSucc i) (Fin.castSucc j)
    ⟨⟨φ, hφ⟩, ⟨ψ (Fin.last h), fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i (ψ.injective hi), by
      ext i; simp only [mem_adjProfile, indEmbFinsetEquiv_apply, φ]
      change G.Adj (ψ (Fin.last h)) (ψ (Fin.castSucc i)) ↔ i ∈ B
      rw [← hψ' (Fin.last h) (Fin.castSucc i), oneVertexExt_adj_last_castSucc]⟩⟩
  invFun := fun ⟨⟨φ, hφ⟩, ⟨x, hx, hprof⟩⟩ ↦
    ⟨extendEmbLast φ x hx, extendEmbLast_mem_oneVertexExt H G hφ hx hprof⟩
  left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext <| Function.Embedding.ext fun u ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) u
    · simp [extendEmbLast_last]
    · simp [extendEmbLast_castSucc]
  right_inv := fun ⟨⟨φ, _⟩, ⟨x, hx, _⟩⟩ ↦ by
    have h1 : Fin.castSuccEmb.trans (extendEmbLast φ x hx) = φ :=
      Function.Embedding.ext fun i ↦ extendEmbLast_castSucc φ x hx i
    refine Sigma.ext (Subtype.ext h1) ?_
    exact (Subtype.heq_iff_coe_eq fun _ ↦ by simp only [h1]).mpr (extendEmbLast_last φ x hx)

private lemma indEmbCount_oneVertexExt_eq_sum_profile [Fintype V] [DecidableEq V]
    {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Fin h)) :
    (H.oneVertexExt B).indEmbCount G = ∑ φ : H.indEmbFinset G,
      (Finset.univ.filter (fun x : V ↦
        x ∉ Set.range φ.1 ∧ G.adjProfile (H.indEmbFinsetEquiv G φ) x = B)).card := by
  classical
  have hc := Fintype.card_congr (oneVertexExtEquiv H G B)
  rw [Fintype.card_coe, ← indEmbCount_def, Fintype.card_sigma] at hc
  simpa only [Fintype.card_subtype] using hc

/-- General one-vertex extension fiber identity for any host graph `G` and `B₀ ⊆ Fin h`. -/
theorem sum_indEmbCount_oneVertexExt_eq [Fintype V] [DecidableEq V] {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset (Fin h)) :
    ∑ B ∈ Finset.univ.filter (B₀ ⊆ ·), (H.oneVertexExt B).indEmbCount G =
      ∑ φ ∈ H.indEmbFinset G,
        (Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ ∧ ∀ i ∈ B₀, G.Adj x (φ i))).card := by
  classical
  simp_rw [indEmbCount_oneVertexExt_eq_sum_profile H G]
  rw [Finset.sum_comm, ← Finset.sum_attach (H.indEmbFinset G)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [← Finset.card_biUnion]
  · congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hB, hx, hp⟩ ↦ ⟨hx, fun i hi ↦ (mem_adjProfile G _ x i).mp (hp.symm ▸ hB hi)⟩,
      fun ⟨hx, ha⟩ ↦ ⟨G.adjProfile (H.indEmbFinsetEquiv G φ) x,
        fun i hi ↦ (mem_adjProfile G _ x i).mpr (ha i hi), hx, rfl⟩⟩
  · intro B₁ _ B₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)

/-- The strongly regular extension factor `e(H, B₀)` for `|B₀| ≤ 2` (`0` for `|B₀| > 2`). -/
def srgExtFactor (v k lam mu : ℕ) {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (B₀ : Finset (Fin h)) : ℤ :=
  match B₀.sort (· ≤ ·) with
  | [] => (v : ℤ) - h
  | [i] => (k : ℤ) - H.degree i
  | [i, j] =>
      (if H.Adj i j then (lam : ℤ) else (mu : ℤ)) -
        ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ)
  | _ => 0

@[simp] theorem srgExtFactor_empty (v k lam mu : ℕ) {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] : srgExtFactor v k lam mu H ∅ = (v : ℤ) - h := by simp [srgExtFactor]

@[simp] theorem srgExtFactor_singleton (v k lam mu : ℕ) {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (i : Fin h) : srgExtFactor v k lam mu H {i} = (k : ℤ) - H.degree i := by
  simp [srgExtFactor]

private lemma sort_pair_le {h : ℕ} {i j : Fin h} (hne : i ≠ j) :
    ({i, j} : Finset (Fin h)).sort (· ≤ ·) = [i, j] ∨
      ({i, j} : Finset (Fin h)).sort (· ≤ ·) = [j, i] := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; rw [Finset.sort_insert (r := (· ≤ ·))
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hlt.le) (by simp [hne]),
      Finset.sort_singleton]
  · right; rw [Finset.pair_comm, Finset.sort_insert (r := (· ≤ ·))
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hgt.le) (by simp [hne.symm]),
      Finset.sort_singleton]

theorem srgExtFactor_pair_adj (v k lam mu : ℕ) {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] {i j : Fin h} (hadj : H.Adj i j) :
    srgExtFactor v k lam mu H {i, j} =
      (lam : ℤ) - ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ) := by
  rcases sort_pair_le hadj.ne with hs | hs <;>
    simp [srgExtFactor, hs, hadj, hadj.symm, Finset.inter_comm]

theorem srgExtFactor_pair_not_adj (v k lam mu : ℕ) {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] {i j : Fin h} (hne : i ≠ j) (hnadj : ¬ H.Adj i j) :
    srgExtFactor v k lam mu H {i, j} =
      (mu : ℤ) - ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ) := by
  have hnadj' : ¬ H.Adj j i := fun ha ↦ hnadj ha.symm
  rcases sort_pair_le hne with hs | hs <;>
    simp [srgExtFactor, hs, hnadj, hnadj', Finset.inter_comm]

private lemma srgExtFactor_const_fiber [Fintype V] [DecidableEq V] {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset (Fin h)) (c : ℤ) (hf : ∀ φ ∈ H.indEmbFinset G,
      ((Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ ∧ ∀ i ∈ B₀, G.Adj x (φ i))).card : ℤ) = c) :
    c * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter (B₀ ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) := by
  have hcast :
      ∑ B ∈ Finset.univ.filter (B₀ ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) =
        ∑ φ ∈ H.indEmbFinset G, ((Finset.univ.filter
          (fun x : V ↦ x ∉ Set.range φ ∧ ∀ i ∈ B₀, G.Adj x (φ i))).card : ℤ) := by
    exact_mod_cast sum_indEmbCount_oneVertexExt_eq H G B₀
  rw [hcast, Finset.sum_congr rfl hf, Finset.sum_const, indEmbCount_def, nsmul_eq_mul, mul_comm]

/-- Strongly regular extension identity for `B₀ = ∅`: `(v - h) · N_H(G) = ∑_B N_{H_B}(G)`. -/
theorem srgExtFactor_empty_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith v k lam mu) :
    ((v : ℤ) - h) * (H.indEmbCount G : ℤ) =
      ∑ B : Finset (Fin h), ((H.oneVertexExt B).indEmbCount G : ℤ) := by
  classical
  have h0 := srgExtFactor_const_fiber H G ∅ ((v : ℤ) - h) fun φ _ ↦ by
    have hc : Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ ∧ ∀ i ∈ (∅ : Finset (Fin h)),
        G.Adj x (φ i)) = Finset.univ \ (Finset.univ.map φ) := by ext x; simp
    rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, hSRG.card]
    exact Nat.cast_sub (by
      rw [← hSRG.card, ← Fintype.card_fin h]; exact Fintype.card_le_of_injective φ φ.injective)
  simpa [Finset.empty_subset] using h0

/-- Strongly regular extension identity for `B₀ = {i}`:
`(k - deg_H(i)) · N_H(G) = ∑_{i ∈ B} N_{H_B}(G)`. -/
theorem srgExtFactor_singleton_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith v k lam mu) (i : Fin h) :
    ((k : ℤ) - H.degree i) * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter ({i} ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) := by
  classical
  refine srgExtFactor_const_fiber H G {i} ((k : ℤ) - H.degree i) fun φ hφ ↦ ?_
  have hφ' := (mem_indEmbFinset H G φ).mp hφ
  have hset : Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ ∧
        ∀ a ∈ ({i} : Finset (Fin h)), G.Adj x (φ a)) =
      G.neighborFinset (φ i) \ (H.neighborFinset i).map φ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_map]
    exact ⟨fun ⟨hx, ha⟩ ↦ ⟨ha.symm, fun ⟨j, _, hj⟩ ↦ hx ⟨j, hj⟩⟩,
      fun ⟨ha, hn⟩ ↦ ⟨fun ⟨j, hj⟩ ↦ hn ⟨j, (hφ' i j).mpr (hj ▸ ha), hj⟩, ha.symm⟩⟩
  have hsub : (H.neighborFinset i).map φ ⊆ G.neighborFinset (φ i) := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_neighborFinset G _ _).mpr ((hφ' i j).mp ((mem_neighborFinset H _ _).mp hj))
  rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_map, G.card_neighborFinset_eq_degree,
    H.card_neighborFinset_eq_degree, hSRG.regular.degree_eq]
  exact Nat.cast_sub (by
    rw [← hSRG.regular.degree_eq (φ i), ← G.card_neighborFinset_eq_degree,
      ← H.card_neighborFinset_eq_degree, ← Finset.card_map φ]; exact Finset.card_le_card hsub)

private lemma srgExtFactor_pair_common [Fintype V] {h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] {i j : Fin h} {c : ℕ}
    (hc : ∀ φ ∈ H.indEmbFinset G, Fintype.card (G.commonNeighbors (φ i) (φ j)) = c) :
    ((c : ℤ) - ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ)) * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter ({i, j} ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) := by
  classical
  refine srgExtFactor_const_fiber H G {i, j} _ fun φ hφ ↦ ?_
  have hφ' := (mem_indEmbFinset H G φ).mp hφ
  have hset : Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ ∧
        ∀ a ∈ ({i, j} : Finset (Fin h)), G.Adj x (φ a)) =
      (G.neighborFinset (φ i) ∩ G.neighborFinset (φ j)) \
        (H.neighborFinset i ∩ H.neighborFinset j).map φ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_sdiff, Finset.mem_inter,
      mem_neighborFinset, Finset.mem_map]
    exact ⟨fun ⟨hx, hxi, hxj⟩ ↦ ⟨⟨hxi.symm, hxj.symm⟩, fun ⟨u, _, hu⟩ ↦ hx ⟨u, hu⟩⟩,
      fun ⟨⟨hix, hjx⟩, hn⟩ ↦ ⟨fun ⟨u, hu⟩ ↦
        hn ⟨u, ⟨(hφ' i u).mpr (hu ▸ hix), (hφ' j u).mpr (hu ▸ hjx)⟩, hu⟩, hix.symm, hjx.symm⟩⟩
  have hsub : (H.neighborFinset i ∩ H.neighborFinset j).map φ ⊆
      G.neighborFinset (φ i) ∩ G.neighborFinset (φ j) := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hui, huj⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G _ _).mpr ((hφ' i u).mp ((mem_neighborFinset H _ _).mp hui)),
       (mem_neighborFinset G _ _).mpr ((hφ' j u).mp ((mem_neighborFinset H _ _).mp huj))⟩
  have hcn : (G.neighborFinset (φ i) ∩ G.neighborFinset (φ j)).card = c := by
    rw [← hc φ hφ, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by simpa [commonNeighbors, neighborSet] using hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by simpa [commonNeighbors, neighborSet] using hx⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_map, hcn]
  exact Nat.cast_sub (by rw [← hcn, ← Finset.card_map φ]; exact Finset.card_le_card hsub)

/-- Strongly regular extension identity for an adjacent pair `B₀ = {i, j}`. -/
theorem srgExtFactor_pair_adj_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith v k lam mu) {i j : Fin h} (hadj : H.Adj i j) :
    ((lam : ℤ) - ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ)) * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter ({i, j} ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) :=
  srgExtFactor_pair_common H G fun φ hφ ↦
    hSRG.of_adj (φ i) (φ j) (((mem_indEmbFinset H G φ).mp hφ i j).mp hadj)

/-- Strongly regular extension identity for a non-adjacent distinct pair `B₀ = {i, j}`. -/
theorem srgExtFactor_pair_not_adj_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith v k lam mu) {i j : Fin h} (hne : i ≠ j) (hnadj : ¬ H.Adj i j) :
    ((mu : ℤ) - ((H.neighborFinset i ∩ H.neighborFinset j).card : ℤ)) * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter ({i, j} ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) :=
  srgExtFactor_pair_common H G fun φ hφ ↦
    hSRG.of_not_adj (φ.injective.ne hne)
      (fun ha ↦ hnadj (((mem_indEmbFinset H G φ).mp hφ i j).mpr ha))

/-- Unified strongly regular one-vertex extension identity for `B₀ ⊆ Fin h` with `B₀.card ≤ 2`. -/
theorem srgExtFactor_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] (hSRG : G.IsSRGWith v k lam mu)
    {B₀ : Finset (Fin h)} (hB₀ : B₀.card ≤ 2) :
    srgExtFactor v k lam mu H B₀ * (H.indEmbCount G : ℤ) =
      ∑ B ∈ Finset.univ.filter (B₀ ⊆ ·), ((H.oneVertexExt B).indEmbCount G : ℤ) := by
  have hc : B₀.card = 0 ∨ B₀.card = 1 ∨ B₀.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, srgExtFactor_empty]
    simpa [Finset.empty_subset] using srgExtFactor_empty_mul_indEmbCount H hSRG
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [srgExtFactor_singleton]; exact srgExtFactor_singleton_mul_indEmbCount H hSRG i
  · obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp h2
    by_cases hadj : H.Adj i j
    · rw [srgExtFactor_pair_adj v k lam mu H hadj]
      exact srgExtFactor_pair_adj_mul_indEmbCount H hSRG hadj
    · rw [srgExtFactor_pair_not_adj v k lam mu H hne hadj]
      exact srgExtFactor_pair_not_adj_mul_indEmbCount H hSRG hne hadj

/-- `ℕ`-valued strongly regular extension identity whenever `0 ≤ srgExtFactor v k lam mu H B₀`. -/
theorem srgExtFactor_toNat_mul_indEmbCount [Fintype V] {h v k lam mu : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith v k lam mu) {B₀ : Finset (Fin h)} (hB₀ : B₀.card ≤ 2)
    (hnn : 0 ≤ srgExtFactor v k lam mu H B₀) :
    (srgExtFactor v k lam mu H B₀).toNat * H.indEmbCount G =
      ∑ B ∈ Finset.univ.filter (B₀ ⊆ ·), (H.oneVertexExt B).indEmbCount G := by
  have hz := srgExtFactor_mul_indEmbCount H hSRG hB₀
  rw [← Int.toNat_of_nonneg hnn] at hz; exact_mod_cast hz

end OneVertexExtension

/-! ### Degree-Based and Spanning-Tree Upper Bounds -/

section DegreeBounds

variable {V : Type*}

/-- Product upper bound for splitting `Fin (h₁ + h₂)` into `Fin h₁` and `Fin h₂`. -/
theorem indEmbCount_le_mul_of_split [Fintype V] {h₁ h₂ : ℕ} (H : SimpleGraph (Fin (h₁ + h₂)))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    H.indEmbCount G ≤
      (H.comap (Fin.castAdd h₂)).indEmbCount G * (H.comap (Fin.natAdd h₁)).indEmbCount G := by
  let split : (H ↪g G) → ((H.comap (Fin.castAdd h₂)) ↪g G) × ((H.comap (Fin.natAdd h₁)) ↪g G) :=
    fun φ ↦ (φ.comp (Embedding.comap (Fin.castAddEmb h₂) H),
      φ.comp (Embedding.comap (Fin.natAddEmb h₁) H))
  have hinj : Function.Injective split := by
    intro φ₁ φ₂ h; ext i
    by_cases hi : i.val < h₁
    · have h1 := DFunLike.congr_fun (congrArg Prod.fst h) ⟨i.val, hi⟩
      change φ₁ (Fin.castAdd h₂ ⟨i.val, hi⟩) = φ₂ (Fin.castAdd h₂ ⟨i.val, hi⟩) at h1
      simpa [Fin.castAdd] using h1
    · have hj : i.val - h₁ < h₂ := by omega
      have h2 := DFunLike.congr_fun (congrArg Prod.snd h) ⟨i.val - h₁, hj⟩
      have heq : Fin.natAdd h₁ ⟨i.val - h₁, hj⟩ = i := Fin.ext (by simp; omega)
      change φ₁ (Fin.natAdd h₁ ⟨i.val - h₁, hj⟩) = φ₂ (Fin.natAdd h₁ ⟨i.val - h₁, hj⟩) at h2
      simpa [heq] using h2
  rw [indEmbCount_eq_natCard, indEmbCount_eq_natCard, indEmbCount_eq_natCard, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective split hinj

/-- Connected max-degree spanning bound: if `H` is connected on `Fin h` and `∀ x, G.degree x ≤ k`,
then `N_H(G) ≤ Fintype.card V * k ^ (h - 1)`. -/
theorem indEmbCount_le_card_mul_pow_of_connected [Fintype V] {h k : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : H.Connected) (hdeg : ∀ x : V, G.degree x ≤ k) :
    H.indEmbCount G ≤ Fintype.card V * k ^ (h - 1) := by
  classical
  induction h with
  | zero => exact absurd hconn.nonempty (by simp)
  | succ n ih =>
    cases n with
    | zero => rw [indEmbCount_fin_one]; simp
    | succ m =>
      have : Nontrivial (Fin (m + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨v, hv_conn⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hcard : Fintype.card ({v}ᶜ : Set (Fin (m + 2))) = m + 1 := by
        rw [Fintype.card_compl_set, Fintype.card_fin, Set.card_singleton]; omega
      let e : ({v}ᶜ : Set (Fin (m + 2))) ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard
      let H' : SimpleGraph (Fin (m + 1)) := (H.induce ({v}ᶜ : Set (Fin (m + 2)))).comap e.symm
      let hIso : H' ≃g H.induce ({v}ᶜ : Set (Fin (m + 2))) := Iso.comap e.symm _
      obtain ⟨w, hvw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
      let w' : Fin (m + 1) := e ⟨w, hvw.ne'⟩
      let restrict (φ : H ↪g G) : H' ↪g G :=
        (φ.comp (Embedding.induce ({v}ᶜ : Set (Fin (m + 2))))).comp hIso.toEmbedding
      let step (φ : H ↪g G) : Σ ψ : H' ↪g G, G.neighborFinset (ψ w') :=
        ⟨restrict φ, ⟨φ v, (mem_neighborFinset G _ _).mpr <| by
          have h1 : restrict φ w' = φ w := by
            change φ (e.symm (e ⟨w, hvw.ne'⟩)).1 = φ w; rw [Equiv.symm_apply_apply]
          rw [h1]; exact φ.map_adj_iff.mpr hvw.symm⟩⟩
      have hstep_inj : Function.Injective step := by
        intro φ₁ φ₂ h; ext u
        by_cases huv : u = v
        · exact huv ▸ congrArg (fun p ↦ p.2.1) h
        · have hu := DFunLike.congr_fun (congrArg Sigma.fst h) (e ⟨u, huv⟩)
          change φ₁ (e.symm (e ⟨u, huv⟩)).1 = φ₂ (e.symm (e ⟨u, huv⟩)).1 at hu
          rwa [Equiv.symm_apply_apply] at hu
      have hbound :
          Fintype.card (Σ ψ : H' ↪g G, G.neighborFinset (ψ w')) ≤ Fintype.card (H' ↪g G) * k := by
        rw [Fintype.card_sigma]
        calc ∑ ψ : H' ↪g G, Fintype.card (G.neighborFinset (ψ w'))
            ≤ ∑ _ψ : H' ↪g G, k := Finset.sum_le_sum fun ψ _ ↦ by
                rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]; exact hdeg _
          _ = Fintype.card (H' ↪g G) * k := by simp
      calc H.indEmbCount G = Nat.card (H ↪g G) := indEmbCount_eq_natCard H G
        _ ≤ Fintype.card (Σ ψ : H' ↪g G, G.neighborFinset (ψ w')) := by
            rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective step hstep_inj
        _ ≤ Fintype.card (H' ↪g G) * k := hbound
        _ = H'.indEmbCount G * k := by rw [indEmbCount_eq_natCard, Nat.card_eq_fintype_card]
        _ ≤ (Fintype.card V * k ^ ((m + 1) - 1)) * k :=
            Nat.mul_le_mul_right k (ih H' (hIso.connected_iff.mpr hv_conn))
        _ = Fintype.card V * k ^ (m + 1) := by simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ]

end DegreeBounds

/-! ### Multi-Vertex All-Adjacent Extensions and Common-Neighbor Moments -/

section CommonApexMoments

variable {V : Type*}

/-- Multi-vertex all-adjacent extension `H ⋆ P` on `Fin (h + j)`. -/
def conePatternExt {h j : ℕ} (H : SimpleGraph (Fin h)) (P : SimpleGraph (Fin j)) :
    SimpleGraph (Fin (h + j)) where
  Adj u v :=
    if hu : u.val < h then
      if hv : v.val < h then H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else True
    else if hv : v.val < h then True else P.Adj ⟨u.val - h, by omega⟩ ⟨v.val - h, by omega⟩
  symm.symm u v := by
    by_cases hu : u.val < h <;> by_cases hv : v.val < h
    · simp only [hu, hv, ↓reduceDIte]; exact fun ha ↦ ha.symm
    · simp only [hu, hv, ↓reduceDIte]; exact id
    · simp only [hu, hv, ↓reduceDIte]; exact id
    · simp only [hu, hv, ↓reduceDIte]; exact fun ha ↦ ha.symm
  loopless.irrefl u := by split_ifs <;> simp

instance instDecidableRelConePatternExt {h j : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (P : SimpleGraph (Fin j)) [DecidableRel P.Adj] : DecidableRel (H.conePatternExt P).Adj :=
  fun u v ↦ by dsimp only [conePatternExt]; infer_instance

@[simp, grind =] theorem conePatternExt_adj_castAdd_castAdd {h j : ℕ} (H : SimpleGraph (Fin h))
    (P : SimpleGraph (Fin j)) (i₁ i₂ : Fin h) :
    (H.conePatternExt P).Adj (Fin.castAdd j i₁) (Fin.castAdd j i₂) ↔ H.Adj i₁ i₂ := by
  simp [conePatternExt]

@[simp] theorem conePatternExt_adj_castAdd_natAdd {h j : ℕ} (H : SimpleGraph (Fin h))
    (P : SimpleGraph (Fin j)) (i : Fin h) (a : Fin j) :
    (H.conePatternExt P).Adj (Fin.castAdd j i) (Fin.natAdd h a) := by simp [conePatternExt]

@[simp] theorem conePatternExt_adj_natAdd_castAdd {h j : ℕ} (H : SimpleGraph (Fin h))
    (P : SimpleGraph (Fin j)) (a : Fin j) (i : Fin h) :
    (H.conePatternExt P).Adj (Fin.natAdd h a) (Fin.castAdd j i) := by simp [conePatternExt]

@[simp, grind =] theorem conePatternExt_adj_natAdd_natAdd {h j : ℕ} (H : SimpleGraph (Fin h))
    (P : SimpleGraph (Fin j)) (a₁ a₂ : Fin j) :
    (H.conePatternExt P).Adj (Fin.natAdd h a₁) (Fin.natAdd h a₂) ↔ P.Adj a₁ a₂ := by
  simp [conePatternExt]

/-- Number `t_φ` of common neighbors of `φ(Fin h)` in `G`. -/
def commonApexCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {h : ℕ} {H : SimpleGraph (Fin h)} (φ : H ↪g G) : ℕ :=
  (Finset.univ.filter (fun z : V ↦ ∀ i : Fin h, G.Adj z (φ i))).card

theorem commonApexCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {h : ℕ} {H : SimpleGraph (Fin h)} (φ : H ↪g G) :
    G.commonApexCount φ = (Finset.univ.filter (fun z : V ↦ ∀ i : Fin h, G.Adj z (φ i))).card := rfl

/-- Common-neighbor falling-factorial moment identity:
`∑ φ, (G.commonApexCount φ).descFactorial j = ∑ P, (H.conePatternExt P).indEmbCount G`. -/
theorem sum_commonApexCount_descFactorial [Fintype V] {h j : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ P : SimpleGraph (Fin j), DecidableRel P.Adj] :
    ∑ φ : H.indEmbFinset G, (G.commonApexCount (H.indEmbFinsetEquiv G φ)).descFactorial j =
      ∑ P : SimpleGraph (Fin j), (H.conePatternExt P).indEmbCount G := by
  classical
  let A (φ : H.indEmbFinset G) : Finset V :=
    Finset.univ.filter (fun z : V ↦ ∀ i : Fin h, G.Adj z (φ.1 i))
  let LHS := Σ φ : H.indEmbFinset G, Fin j ↪ A φ
  let RHS := Σ P : SimpleGraph (Fin j), (H.conePatternExt P).indEmbFinset G
  let bwd : RHS → LHS := fun ⟨P, ⟨ψ, hψ⟩⟩ ↦
    have hψ' := (mem_indEmbFinset _ _ _).mp hψ
    let φ : Fin h ↪ V := (Fin.castAddEmb j).trans ψ
    have hφ : φ ∈ H.indEmbFinset G := (mem_indEmbFinset _ _ _).mpr fun i₁ i₂ ↦ by
      simpa [φ] using hψ' (Fin.castAdd j i₁) (Fin.castAdd j i₂)
    ⟨⟨φ, hφ⟩, ⟨fun a ↦ ⟨ψ (Fin.natAdd h a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
      simpa [φ] using (hψ' (Fin.natAdd h a) (Fin.castAdd j i)).mp
        (conePatternExt_adj_natAdd_castAdd H P a i)⟩⟩,
      fun a₁ a₂ ha ↦ Fin.natAdd_injective j h (ψ.injective (congrArg Subtype.val ha))⟩⟩
  have hbij : Function.Bijective bwd := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P₁, ⟨ψ₁, hψ₁⟩⟩ ⟨P₂, ⟨ψ₂, hψ₂⟩⟩ heq
      have hψeq : ψ₁ = ψ₂ := by
        ext u; exact Fin.addCases
          (fun i ↦ DFunLike.congr_fun (congrArg (fun p : LHS ↦ p.1.1) heq) i)
          (fun a ↦ congrArg (fun p : LHS ↦ (p.2 a).1) heq) u
      have hPeq : P₁ = P₂ := by
        ext a₁ a₂
        rw [← conePatternExt_adj_natAdd_natAdd H P₁, ← conePatternExt_adj_natAdd_natAdd H P₂,
          (mem_indEmbFinset _ _ _).mp hψ₁, (mem_indEmbFinset _ _ _).mp hψ₂, hψeq]
      subst hPeq; subst hψeq; rfl
    · rintro ⟨⟨φ, hφ⟩, α⟩
      have hφ' := (mem_indEmbFinset H G φ).mp hφ
      let P : SimpleGraph (Fin j) := G.comap (fun a ↦ (α a).1)
      let ψfun : Fin (h + j) → V := Fin.addCases (fun i ↦ φ i) (fun a ↦ (α a).1)
      have hψ_l (i : Fin h) : ψfun (Fin.castAdd j i) = φ i := by simp [ψfun]
      have hψ_r (a : Fin j) : ψfun (Fin.natAdd h a) = (α a).1 := by simp [ψfun]
      have hψinj : Function.Injective ψfun := by
        intro u v
        refine Fin.addCases (fun i₁ ↦ ?_) (fun a₁ ↦ ?_) u <;>
          refine Fin.addCases (fun i₂ ↦ ?_) (fun a₂ ↦ ?_) v <;> intro huv
        · exact congrArg (Fin.castAdd j) (φ.injective (by simpa [hψ_l] using huv))
        · exact absurd (by simpa [hψ_l, hψ_r] using huv) ((Finset.mem_filter.mp (α a₂).2).2 i₁).ne'
        · exact absurd (by simpa [hψ_l, hψ_r] using huv.symm)
            ((Finset.mem_filter.mp (α a₁).2).2 i₂).ne'
        · exact congrArg (Fin.natAdd h) (α.injective (Subtype.ext (by simpa [hψ_r] using huv)))
      let ψ : Fin (h + j) ↪ V := ⟨ψfun, hψinj⟩
      have hψ : ψ ∈ (H.conePatternExt P).indEmbFinset G := (mem_indEmbFinset _ _ _).mpr fun u v ↦ by
        refine Fin.addCases (fun i₁ ↦ ?_) (fun a₁ ↦ ?_) u <;>
          refine Fin.addCases (fun i₂ ↦ ?_) (fun a₂ ↦ ?_) v
        · simpa [ψ, hψ_l] using hφ' i₁ i₂
        · simp [ψ, hψ_l, hψ_r, ((Finset.mem_filter.mp (α a₂).2).2 i₁).symm]
        · simp [ψ, hψ_l, hψ_r, (Finset.mem_filter.mp (α a₁).2).2 i₂]
        · simp [ψ, hψ_r, P]
      have h1 : (Fin.castAddEmb j).trans ψ = φ := Function.Embedding.ext hψ_l
      have hsub1 : (⟨(Fin.castAddEmb j).trans ψ, h1.symm ▸ hφ⟩ : H.indEmbFinset G) = ⟨φ, hφ⟩ :=
        Subtype.ext h1
      refine ⟨⟨P, ⟨ψ, hψ⟩⟩, Sigma.ext hsub1 ?_⟩
      have hgen : ∀ (x y : H.indEmbFinset G) (_ : x = y) (β : Fin j ↪ A x) (γ : Fin j ↪ A y),
          (∀ a : Fin j, (β a).1 = (γ a).1) → HEq β γ := by
        rintro x _ rfl β γ hfg; exact heq_of_eq (Function.Embedding.ext fun a ↦ Subtype.ext (hfg a))
      exact hgen _ _ hsub1 _ α hψ_r
  have hcard : Fintype.card LHS = Fintype.card RHS :=
    Fintype.card_congr (Equiv.ofBijective bwd hbij).symm
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcard
  simp_rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    ← indEmbCount_def] at hcard
  exact hcard

/-- Integer quartic inequality on common-neighbor moments `T_0(H), …, T_4(H)`. -/
theorem sum_commonApexCount_quartic_nonneg [Fintype V] {h : ℕ} (H : SimpleGraph (Fin h))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ j : ℕ, ∀ P : SimpleGraph (Fin j), DecidableRel P.Adj] (a b : ℤ) :
    let T (j : ℕ) : ℤ := ∑ P : SimpleGraph (Fin j), ((H.conePatternExt P).indEmbCount G : ℤ)
    0 ≤ T 4 + (4 - 2 * a - 2 * b) * T 3
      + (a ^ 2 + b ^ 2 + 4 * a * b - 3 * a - 3 * b + 2) * T 2
      - 2 * a * b * (a + b) * T 1 + a * (a + 1) * b * (b + 1) * T 0 := by
  classical
  intro T
  have hT (j : ℕ) : T j = ∑ φ : H.indEmbFinset G,
      intFallingFactorial (G.commonApexCount (H.indEmbFinsetEquiv G φ) : ℤ) j := by
    have hnat : ∑ P : SimpleGraph (Fin j), (H.conePatternExt P).indEmbCount G =
        ∑ φ : H.indEmbFinset G, (G.commonApexCount (H.indEmbFinsetEquiv G φ)).descFactorial j := by
      rw [sum_commonApexCount_descFactorial H G]
      exact Finset.sum_congr rfl fun P _ ↦ indEmbCount_congr_decidable _ _ _ _ _ _
    change ∑ P : SimpleGraph (Fin j), ((H.conePatternExt P).indEmbCount G : ℤ) = _
    rw [← Nat.cast_sum, hnat, Nat.cast_sum]; simp_rw [intFallingFactorial_natCast]
  rw [hT 4, hT 3, hT 2, hT 1, hT 0]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg (N := ℤ) fun φ _ ↦ ?_
  rw [← int_quartic_eq_fallingFactorial a b (G.commonApexCount (H.indEmbFinsetEquiv G φ) : ℤ)]
  exact int_quartic_nonneg a b _

end CommonApexMoments

/-! ### Pair-Kernel Double Counting -/

section PairKernelDoubleCounting

variable {V : Type*}

/-- Pair-kernel sum `S(H, Φ)` over labeled embeddings `φ : H ↪g G` and exterior pairs `(x, y)`. -/
noncomputable def profilePairSum {R : Type*} [CommRing R] [Fintype V] [DecidableEq V] {m : ℕ}
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → R) : R :=
  ∑ φ : H.indEmbFinset G,
    ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1),
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ Set.range φ.1),
        Φ (G.adjProfile (H.indEmbFinsetEquiv G φ) x) (G.adjProfile (H.indEmbFinsetEquiv G φ) y)
          (decide (x = y)) (decide (G.Adj x y))

theorem profilePairSum_def {R : Type*} [CommRing R] [Fintype V] [DecidableEq V] {m : ℕ}
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → R) :
    H.profilePairSum G Φ = ∑ φ : H.indEmbFinset G,
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1),
        ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ Set.range φ.1),
          Φ (G.adjProfile (H.indEmbFinsetEquiv G φ) x) (G.adjProfile (H.indEmbFinsetEquiv G φ) y)
            (decide (x = y)) (decide (G.Adj x y)) := rfl

private lemma indEmbCount_twoVertexExt_eq_sum_profile [Fintype V] [DecidableEq V] {m : ℕ}
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₁ B₂ : Finset (Fin m)) (adj : Bool) :
    ((H.oneVertexExt B₁).oneVertexExt
      (if adj then B₂.map Fin.castSuccEmb ∪ {Fin.last m} else B₂.map Fin.castSuccEmb)).indEmbCount
        G = ∑ φ : H.indEmbFinset G, (Finset.univ.filter (fun p : V × V ↦
          p.1 ∉ Set.range φ.1 ∧ p.2 ∉ Set.range φ.1 ∧ p.1 ≠ p.2 ∧
          G.adjProfile (H.indEmbFinsetEquiv G φ) p.1 = B₁ ∧
          G.adjProfile (H.indEmbFinsetEquiv G φ) p.2 = B₂ ∧
          decide (G.Adj p.1 p.2) = adj)).card := by
  classical
  let B₂' := if adj then B₂.map Fin.castSuccEmb ∪ {Fin.last m} else B₂.map Fin.castSuccEmb
  have hmc (i : Fin m) : Fin.castSucc i ∈ B₂' ↔ i ∈ B₂ := by
    cases adj <;> simp [B₂', Fin.castSucc_ne_last]
  have hml : Fin.last m ∈ B₂' ↔ adj = true := by cases adj <;> simp [B₂', Fin.castSucc_ne_last]
  rw [indEmbCount_oneVertexExt_eq_sum_profile (H.oneVertexExt B₁) G B₂',
    Fintype.sum_equiv (oneVertexExtEquiv H G B₁) _
      (fun p ↦ (Finset.univ.filter (fun y : V ↦ y ∉ Set.range p.1.1 ∧ p.2.1 ≠ y ∧
        G.adjProfile (H.indEmbFinsetEquiv G p.1) y = B₂ ∧ decide (G.Adj p.2.1 y) = adj)).card)
      (fun ⟨ψ, hψ⟩ ↦ by
        apply congrArg Finset.card; ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [oneVertexExtEquiv, Equiv.coe_fn_mk]
        refine ⟨fun ⟨hy, hp⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ hy ⟨Fin.castSucc i, hi⟩,
          fun h ↦ hy ⟨Fin.last m, h⟩, ?_, ?_⟩, fun ⟨hy, hxy, hp, ha⟩ ↦ ⟨?_, ?_⟩⟩
        · ext i; simp only [mem_adjProfile, indEmbFinsetEquiv_apply]
          rw [← hmc i, ← hp, mem_adjProfile]; rfl
        · apply Bool.eq_iff_iff.mpr
          refine (decide_eq_true_iff (p := G.Adj (ψ (Fin.last m)) y)).trans ?_
          rw [← hml, ← hp, mem_adjProfile]; exact G.adj_comm _ _
        · rintro ⟨u, hu⟩; exact Fin.lastCases (fun h ↦ hxy h) (fun i h ↦ hy ⟨i, h⟩) u hu
        · ext u; refine Fin.lastCases ?_ (fun i ↦ ?_) u
          · have ha' : G.Adj (ψ (Fin.last m)) y ↔ adj = true := by
              rw [← ha]; exact decide_eq_true_iff.symm
            simp only [mem_adjProfile, indEmbFinsetEquiv_apply, hml, ← ha', SimpleGraph.adj_comm]
          · simp only [mem_adjProfile, indEmbFinsetEquiv_apply, hmc, ← hp]; rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  let f (x : {x : V // x ∉ Set.range φ.1 ∧ G.adjProfile (H.indEmbFinsetEquiv G φ) x = B₁}) :=
    Finset.univ.filter (fun y : V ↦ y ∉ Set.range φ.1 ∧ x.1 ≠ y ∧
      G.adjProfile (H.indEmbFinsetEquiv G φ) y = B₂ ∧ decide (G.Adj x.1 y) = adj)
  let target := Finset.univ.filter (fun p : V × V ↦ p.1 ∉ Set.range φ.1 ∧ p.2 ∉ Set.range φ.1 ∧
    p.1 ≠ p.2 ∧ G.adjProfile (H.indEmbFinsetEquiv G φ) p.1 = B₁ ∧
    G.adjProfile (H.indEmbFinsetEquiv G φ) p.2 = B₂ ∧ decide (G.Adj p.1 p.2) = adj)
  change ∑ x, (f x).card = target.card
  rw [← Finset.card_sigma, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨⟨x, hx⟩, y⟩, hxy⟩ ↦ ⟨(x, y), by
        have hy := (Finset.mem_sigma.mp hxy).2
        simp only [f, target, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨hx.1, hy.1, hy.2.1, hx.2, hy.2.2⟩⟩
      invFun := fun ⟨⟨x, y⟩, hp⟩ ↦ by
        simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨⟨x, hp.1, hp.2.2.2.1⟩, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Direct two-vertex extension expansion of `profilePairSum` over any commutative ring `R`. -/
theorem profilePairSum_eq_oneVertexExt {R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → R) :
    H.profilePairSum G Φ =
      (∑ B : Finset (Fin m), Φ B B true false * ((H.oneVertexExt B).indEmbCount G : R)) +
      ∑ B₁ : Finset (Fin m), ∑ B₂ : Finset (Fin m),
        (Φ B₁ B₂ false true * (((H.oneVertexExt B₁).oneVertexExt
          (B₂.map Fin.castSuccEmb ∪ {Fin.last m})).indEmbCount G : R) +
         Φ B₁ B₂ false false * (((H.oneVertexExt B₁).oneVertexExt
          (B₂.map Fin.castSuccEmb)).indEmbCount G : R)) := by
  classical
  let cnt (φ : H.indEmbFinset G) (B₁ B₂ : Finset (Fin m)) (b : Bool) : R :=
    ((Finset.univ.filter (fun p : V × V ↦ p.1 ∉ Set.range φ.1 ∧ p.2 ∉ Set.range φ.1 ∧ p.1 ≠ p.2 ∧
      G.adjProfile (H.indEmbFinsetEquiv G φ) p.1 = B₁ ∧
      G.adjProfile (H.indEmbFinsetEquiv G φ) p.2 = B₂ ∧ decide (G.Adj p.1 p.2) = b)).card : R)
  have h1 := fun B ↦ indEmbCount_oneVertexExt_eq_sum_profile H G B
  have h2t := fun B₁ B₂ ↦ by
    simpa only [↓reduceIte] using indEmbCount_twoVertexExt_eq_sum_profile H G B₁ B₂ true
  have h2f := fun B₁ B₂ ↦ by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      indEmbCount_twoVertexExt_eq_sum_profile H G B₁ B₂ false
  simp_rw [h1, h2t, h2f, Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib]
  have hswap (b : Bool) :
      ∑ B₁ : Finset (Fin m), ∑ B₂ : Finset (Fin m), ∑ φ : H.indEmbFinset G,
        Φ B₁ B₂ false b * cnt φ B₁ B₂ b =
      ∑ φ : H.indEmbFinset G, ∑ B₁ : Finset (Fin m), ∑ B₂ : Finset (Fin m),
        Φ B₁ B₂ false b * cnt φ B₁ B₂ b := by
    trans ∑ B₁, ∑ φ, ∑ B₂, Φ B₁ B₂ false b * cnt φ B₁ B₂ b
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  conv_rhs => rw [Finset.sum_comm, hswap true, hswap false,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [profilePairSum_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  let extV := Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1)
  let prof (x : V) : Finset (Fin m) := G.adjProfile (H.indEmbFinsetEquiv G φ) x
  have hdiag : ∑ x ∈ extV, Φ (prof x) (prof x) true false = ∑ B : Finset (Fin m),
      Φ B B true false *
        ((Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1 ∧ prof x = B)).card : R) := by
    rw [← Finset.sum_fiberwise (s := extV) (g := prof)
      (f := fun x ↦ Φ (prof x) (prof x) true false)]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hf : extV.filter (fun x ↦ prof x = B) =
        Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1 ∧ prof x = B) := by ext x; simp [extV]
    rw [hf, Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hoff (b : Bool) :
      ∑ p ∈ (extV ×ˢ extV).filter (fun p ↦ p.1 ≠ p.2 ∧ decide (G.Adj p.1 p.2) = b),
        Φ (prof p.1) (prof p.2) false b =
      ∑ B₁ : Finset (Fin m), ∑ B₂ : Finset (Fin m), Φ B₁ B₂ false b * cnt φ B₁ B₂ b := by
    rw [← Finset.sum_product', ← Finset.sum_fiberwise
      (s := (extV ×ˢ extV).filter (fun p ↦ p.1 ≠ p.2 ∧ decide (G.Adj p.1 p.2) = b))
      (g := fun p ↦ (prof p.1, prof p.2)) (f := fun p ↦ Φ (prof p.1) (prof p.2) false b),
      Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hf : ((extV ×ˢ extV).filter (fun p ↦ p.1 ≠ p.2 ∧ decide (G.Adj p.1 p.2) = b)).filter
          (fun p ↦ (prof p.1, prof p.2) = B) =
        Finset.univ.filter (fun p : V × V ↦ p.1 ∉ Set.range φ.1 ∧ p.2 ∉ Set.range φ.1 ∧
          p.1 ≠ p.2 ∧ prof p.1 = B.1 ∧ prof p.2 = B.2 ∧ decide (G.Adj p.1 p.2) = b) := by
      ext p; simp [extV, Prod.ext_iff]; tauto
    rw [hf, Finset.sum_congr rfl (fun p hp ↦ by
      have h := (Finset.mem_filter.mp hp).2; rw [h.2.2.2.1, h.2.2.2.2.1]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  change ∑ x ∈ extV, ∑ y ∈ extV, Φ (prof x) (prof y) (decide (x = y)) (decide (G.Adj x y)) = _
  rw [← hdiag, ← hoff true, ← hoff false, ← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not (extV ×ˢ extV) (fun p : V × V ↦ p.1 = p.2)]
  congr 1
  · refine Finset.sum_bij (fun (p : V × V) _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; simp [SimpleGraph.irrefl])
  · rw [← Finset.sum_filter_add_sum_filter_not
      ((extV ×ˢ extV).filter (fun p : V × V ↦ ¬ p.1 = p.2))
      (fun p : V × V ↦ decide (G.Adj p.1 p.2) = true)]
    simp only [Finset.filter_filter, Bool.not_eq_true]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun p hp ↦ by
        obtain ⟨_, hne, hadj⟩ := Finset.mem_filter.mp hp; simp [hne, hadj])
      (Finset.sum_congr rfl fun p hp ↦ by
        obtain ⟨_, hne, hadj⟩ := Finset.mem_filter.mp hp; simp [hne, hadj])

/-- Abstract pair-kernel coefficient `c_{H, Φ}(F)` over a field `K`. -/
noncomputable def pairKernelCoeff {K : Type*} [Field K] {m n : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → K)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] : K :=
  (F.autCount : K)⁻¹ * ∑ ψ : H.indEmbFinset F,
    ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a ∉ Set.range ψ.1),
      ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b ∉ Set.range ψ.1),
        if Set.range ψ.1 ∪ ({a, b} : Set (Fin n)) = Set.univ then
          Φ (F.adjProfile (H.indEmbFinsetEquiv F ψ) a) (F.adjProfile (H.indEmbFinsetEquiv F ψ) b)
            (decide (a = b)) (decide (F.Adj a b))
        else 0

theorem pairKernelCoeff_def {K : Type*} [Field K] {m n : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → K)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    pairKernelCoeff H Φ F = (F.autCount : K)⁻¹ * ∑ ψ : H.indEmbFinset F,
      ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a ∉ Set.range ψ.1),
        ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b ∉ Set.range ψ.1),
          if Set.range ψ.1 ∪ ({a, b} : Set (Fin n)) = Set.univ then
            Φ (F.adjProfile (H.indEmbFinsetEquiv F ψ) a)
              (F.adjProfile (H.indEmbFinsetEquiv F ψ) b)
              (decide (a = b)) (decide (F.Adj a b))
          else 0 := rfl

/-- Transversal pair-kernel double counting over a characteristic-zero field `K`. -/
theorem profilePairSum_eq_sum_pairKernelCoeff {K : Type*} [Field K] [CharZero K]
    [Fintype V] [DecidableEq V] {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : Finset (Fin m) → Finset (Fin m) → Bool → Bool → K)
    (reps₁ : Finset (SimpleGraph (Fin (m + 1))))
    [∀ F : SimpleGraph (Fin (m + 1)), DecidableRel F.Adj]
    (hcover₁ : ∀ F' : SimpleGraph (Fin (m + 1)), ∃ F ∈ reps₁, Nonempty (F' ≃g F))
    (hpair₁ : ∀ F₁ ∈ reps₁, ∀ F₂ ∈ reps₁, Nonempty (F₁ ≃g F₂) → F₁ = F₂)
    (reps₂ : Finset (SimpleGraph (Fin (m + 2))))
    [∀ F : SimpleGraph (Fin (m + 2)), DecidableRel F.Adj]
    (hcover₂ : ∀ F' : SimpleGraph (Fin (m + 2)), ∃ F ∈ reps₂, Nonempty (F' ≃g F))
    (hpair₂ : ∀ F₁ ∈ reps₂, ∀ F₂ ∈ reps₂, Nonempty (F₁ ≃g F₂) → F₁ = F₂) :
    H.profilePairSum G Φ =
      (∑ F ∈ reps₁, pairKernelCoeff H Φ F * (F.indEmbCount G : K)) +
      (∑ F ∈ reps₂, pairKernelCoeff H Φ F * (F.indEmbCount G : K)) := by
  classical
  let innerSum (S : Finset V) : K := ∑ φ : H.indEmbFinset G,
    ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ Set.range φ.1),
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ Set.range φ.1),
        if Finset.univ.map φ.1 ∪ {x, y} = S then
          Φ (G.adjProfile (H.indEmbFinsetEquiv G φ) x) (G.adjProfile (H.indEmbFinsetEquiv G φ) y)
            (decide (x = y)) (decide (G.Adj x y))
        else 0
  have hinner_iso {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
      (S : Finset V) (e : F ≃g G.induce (S : Set V)) :
      (F.autCount : K) * pairKernelCoeff H Φ F = innerSum S := by
    rw [pairKernelCoeff_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr F.autCount_pos.ne')]
    let emb : Fin n ↪ V := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    have hemb_adj (u v : Fin n) : G.Adj (emb u) (emb v) ↔ F.Adj u v := by
      simpa [emb] using e.map_adj_iff (v := u) (w := v)
    have hmem_emb (u : Fin n) : emb u ∈ S := (e u).2
    have hrestrict : innerSum S =
        ∑ φ ∈ Finset.univ.filter (fun φ : H.indEmbFinset G ↦ Finset.univ.map φ.1 ⊆ S),
          ∑ x ∈ S.filter (fun x ↦ x ∉ Set.range φ.1),
            ∑ y ∈ S.filter (fun y ↦ y ∉ Set.range φ.1),
              if Finset.univ.map φ.1 ∪ {x, y} = S then
                Φ (G.adjProfile (H.indEmbFinsetEquiv G φ) x)
                  (G.adjProfile (H.indEmbFinsetEquiv G φ) y)
                  (decide (x = y)) (decide (G.Adj x y))
              else 0 := by
      dsimp only [innerSum]
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun φ : H.indEmbFinset G ↦ Finset.univ.map φ.1 ⊆ S) Finset.univ)]
      · refine Finset.sum_congr rfl fun φ _ ↦ ?_
        have hsub : S.filter (· ∉ Set.range φ.1) ⊆ Finset.univ.filter (· ∉ Set.range φ.1) :=
          fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_subset hsub]
          intro y hy hyS; refine ite_eq_right_iff.mpr fun hsup ↦ absurd ?_ hyS
          exact Finset.mem_filter.mpr ⟨hsup ▸ by simp, (Finset.mem_filter.mp hy).2⟩
        · intro x hx hxS; refine Finset.sum_eq_zero fun y _ ↦ ?_
          refine ite_eq_right_iff.mpr fun hsup ↦ absurd ?_ hxS
          exact Finset.mem_filter.mpr ⟨hsup ▸ by simp, (Finset.mem_filter.mp hx).2⟩
      · intro φ _ hφS; refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hsup ↦ absurd ?_ hφS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup ▸ Finset.subset_union_left⟩
    rw [hrestrict]
    let lift (ψ : H.indEmbFinset F) : H.indEmbFinset G :=
      ⟨ψ.1.trans emb, (mem_indEmbFinset H G _).mpr fun i j ↦ by
        simpa [hemb_adj] using (mem_indEmbFinset H F ψ.1).mp ψ.2 i j⟩
    refine Finset.sum_bij (fun ψ _ ↦ lift ψ)
      (fun ψ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv; exact hmem_emb (ψ.1 i)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext <| Function.Embedding.ext fun i ↦
        emb.injective (DFunLike.congr_fun (congrArg Subtype.val h) i))
      (fun φ hφ ↦ by
        have hφS (i : Fin m) : φ.1 i ∈ S :=
          (Finset.mem_filter.mp hφ).2 (Finset.mem_map_of_mem _ (Finset.mem_univ i))
        let ψ0 : Fin m ↪ Fin n := ⟨fun i ↦ e.symm ⟨φ.1 i, hφS i⟩,
          fun i j h ↦ φ.1.injective (congrArg Subtype.val (e.symm.injective h))⟩
        have hψ0 : ψ0 ∈ H.indEmbFinset F := (mem_indEmbFinset H F _).mpr fun i j ↦ by
          rw [(mem_indEmbFinset H G φ.1).mp φ.2 i j]
          exact (e.symm.map_adj_iff (v := ⟨φ.1 i, hφS i⟩) (w := ⟨φ.1 j, hφS j⟩)).symm
        exact ⟨⟨ψ0, hψ0⟩, Finset.mem_univ _, Subtype.ext <| Function.Embedding.ext fun i ↦ by
          change (e (e.symm ⟨φ.1 i, hφS i⟩)).1 = φ.1 i; rw [RelIso.apply_symm_apply]⟩)
      (fun ψ _ ↦ ?_)
    have hprof (u : Fin n) : G.adjProfile (H.indEmbFinsetEquiv G (lift ψ)) (emb u) =
        F.adjProfile (H.indEmbFinsetEquiv F ψ) u := by ext i; simp [lift, hemb_adj]
    have hbij_ext (f : Fin n → K) (g : V → K) (hfg : ∀ u, f u = g (emb u)) :
        ∑ u ∈ Finset.univ.filter (· ∉ Set.range ψ.1), f u =
          ∑ x ∈ S.filter (· ∉ Set.range (lift ψ).1), g x :=
      Finset.sum_bij (fun a _ ↦ emb a)
        (fun a ha ↦ Finset.mem_filter.mpr
          ⟨hmem_emb a, fun ⟨i, hi⟩ ↦ (Finset.mem_filter.mp ha).2 ⟨i, emb.injective hi⟩⟩)
        (fun _ _ _ _ h ↦ emb.injective h)
        (fun x hx ↦ ⟨e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun ⟨i, hi⟩ ↦ (Finset.mem_filter.mp hx).2
            ⟨i, by change emb (ψ.1 i) = x; rw [hi]; simp [emb]⟩⟩, by simp [emb]⟩)
        (fun a _ ↦ hfg a)
    refine hbij_ext _ _ fun a ↦ hbij_ext _ _ fun b ↦ ?_
    have hiff : Set.range ψ.1 ∪ ({a, b} : Set (Fin n)) = Set.univ ↔
        Finset.univ.map (lift ψ).1 ∪ {emb a, emb b} = S := by
      constructor
      · intro hu; ext v
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, lift]
        refine ⟨fun h ↦ by
          rcases h with ⟨i, rfl⟩ | rfl | rfl; exacts [hmem_emb _, hmem_emb _, hmem_emb _],
          fun hv ↦ ?_⟩
        have hmem : e.symm ⟨v, hv⟩ ∈ Set.range ψ.1 ∪ ({a, b} : Set (Fin n)) := by rw [hu]; trivial
        have hev : emb (e.symm ⟨v, hv⟩) = v := by simp [emb]
        rcases hmem with ⟨i, hi⟩ | (h | h)
        · exact Or.inl ⟨i, by change emb (ψ.1 i) = v; rw [hi, hev]⟩
        · exact Or.inr (Or.inl (by rw [← h, hev]))
        · exact Or.inr (Or.inr (by rw [← h, hev]))
      · intro hs; ext u
        simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]
        have heu : emb u ∈ Finset.univ.map (lift ψ).1 ∪ {emb a, emb b} := hs.symm ▸ hmem_emb u
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, lift] at heu
        rcases heu with ⟨i, hi⟩ | (h | h)
        · exact Or.inl ⟨i, emb.injective hi⟩
        · exact Or.inr (Or.inl (emb.injective h))
        · exact Or.inr (Or.inr (emb.injective h))
    simp only [hiff, hprof a, hprof b, emb.injective.eq_iff, hemb_adj]
  have hsum_support : H.profilePairSum G Φ =
      (∑ S ∈ (Finset.univ : Finset V).powersetCard (m + 1), innerSum S) +
      (∑ S ∈ (Finset.univ : Finset V).powersetCard (m + 2), innerSum S) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun S h1 h2 ↦ by
      have c1 := (Finset.mem_powersetCard.mp h1).2; have c2 := (Finset.mem_powersetCard.mp h2).2
      omega)]
    simp only [innerSum, profilePairSum_def]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hx' : x ∉ Finset.univ.map φ.1 := by simpa using (Finset.mem_filter.mp hx).2
    have hy' : y ∉ Finset.univ.map φ.1 := by simpa using (Finset.mem_filter.mp hy).2
    have hmem : Finset.univ.map φ.1 ∪ {x, y} ∈
        (Finset.univ : Finset V).powersetCard (m + 1) ∪
        (Finset.univ : Finset V).powersetCard (m + 2) := by
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      by_cases hxy : x = y
      · subst hxy; left; refine ⟨Finset.subset_univ _, ?_⟩
        rw [show Finset.univ.map φ.1 ∪ ({x, x} : Finset V) = insert x (Finset.univ.map φ.1) by
          ext z; simp, Finset.card_insert_of_notMem hx', Finset.card_map, Finset.card_univ,
          Fintype.card_fin]
      · right; refine ⟨Finset.subset_univ _, ?_⟩
        rw [show Finset.univ.map φ.1 ∪ ({x, y} : Finset V) =
          insert x (insert y (Finset.univ.map φ.1)) by ext z; simp,
          Finset.card_insert_of_notMem (by simp [hx', hxy]), Finset.card_insert_of_notMem hy',
          Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
  have hlayer {n : ℕ} (reps : Finset (SimpleGraph (Fin n)))
      [∀ F : SimpleGraph (Fin n), DecidableRel F.Adj]
      (hcover : ∀ F' : SimpleGraph (Fin n), ∃ F ∈ reps, Nonempty (F' ≃g F))
      (hpair : ∀ F₁ ∈ reps, ∀ F₂ ∈ reps, Nonempty (F₁ ≃g F₂) → F₁ = F₂) :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard n, innerSum S =
        ∑ F ∈ reps, pairKernelCoeff H Φ F * (F.indEmbCount G : K) := by
    rw [powersetCard_eq_biUnion_iso G reps hcover, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [Finset.sum_congr rfl (fun S hS ↦
          (hinner_iso F S (Nonempty.some (Finset.mem_filter.mp hS).2)).symm),
        Finset.sum_const, nsmul_eq_mul]
      have hcnt := indEmbCount_eq_autCount_mul_card_induced F G
      rw [Fintype.card_fin] at hcnt; rw [hcnt, Nat.cast_mul]; ring
    · intro F₁ hF₁ F₂ hF₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro S hS₁ hS₂
      exact hne (hpair F₁ hF₁ F₂ hF₂ ⟨(Nonempty.some (Finset.mem_filter.mp hS₁).2).trans
        (Nonempty.some (Finset.mem_filter.mp hS₂).2).symm⟩)
  rw [hsum_support, hlayer reps₁ hcover₁ hpair₁, hlayer reps₂ hcover₂ hpair₂]

end PairKernelDoubleCounting

/-! ### Concrete Nontrivial Witnesses -/

section ConcreteWitnesses

/-- On `K₄`, there are `24` labeled induced embeddings of `K₃`. -/
theorem indEmbCount_top_fin_three_completeGraph_fin_four :
    (⊤ : SimpleGraph (Fin 3)).indEmbCount (⊤ : SimpleGraph (Fin 4)) = 24 := by
  have hSRG : (⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 2 0 := IsSRGWith.top
  simpa using indEmbCount_top_fin_three hSRG

/-- On `K₄ᶜ`, there are `0` labeled induced embeddings of `K₃`. -/
theorem indEmbCount_top_fin_three_bot_fin_four :
    (⊤ : SimpleGraph (Fin 3)).indEmbCount (⊥ : SimpleGraph (Fin 4)) = 0 := by
  have hSRG : (⊥ : SimpleGraph (Fin 4)).IsSRGWith 4 0 0 0 := bot_strongly_regular
  simpa using indEmbCount_top_fin_three hSRG

/-- Concrete strongly regular extension identity `(λ - 1) N_{K₃} = N_{K₄ - e} + N_{K₄}` on `K₄`. -/
theorem srgExtFactor_k3_completeGraph_fin_four :
    ((2 : ℤ) - 1) * (((⊤ : SimpleGraph (Fin 3)).indEmbCount (⊤ : SimpleGraph (Fin 4))) : ℤ) =
      ∑ B ∈ Finset.univ.filter ({(0 : Fin 3), (1 : Fin 3)} ⊆ ·),
        ((((⊤ : SimpleGraph (Fin 3)).oneVertexExt B).indEmbCount
          (⊤ : SimpleGraph (Fin 4))) : ℤ) := by
  have hSRG : (⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 2 0 := IsSRGWith.top
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hcard : (((⊤ : SimpleGraph (Fin 3)).neighborFinset 0 ∩
      (⊤ : SimpleGraph (Fin 3)).neighborFinset 1).card : ℤ) = 1 := by decide
  have h := srgExtFactor_pair_adj_mul_indEmbCount (⊤ : SimpleGraph (Fin 3)) hSRG hadj
  rwa [hcard] at h

/-- The automorphism count of `K₃` is `6`. -/
theorem autCount_top_fin_three : (⊤ : SimpleGraph (Fin 3)).autCount = 6 := by decide

end ConcreteWitnesses

end SimpleGraph
