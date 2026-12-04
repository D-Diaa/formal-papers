module

public import PaperLib.Algebra.Homology.Perturbation
public import PaperLib.AlgebraicTopology.SimplicialComplex.Simplotopal

/-!
# Discrete Morse Theory on Simplotopal Complexes

Discrete vector fields, gradient vector fields, trajectories and extended trajectories with
incidence weights, the Thom--Smale chain complex, and the unperturbed matching contraction on
simplotopal complexes.

## Main declarations

- `Simplotopal.SimplotopalComplex.DiscreteVectorField`: partial codimension-one matching of
  simplotopes.
- `Simplotopal.SimplotopalComplex.IsCritical`, `Simplotopal.SimplotopalComplex.CritCell`: unpaired
  simplotopes.
- `Simplotopal.SimplotopalComplex.Trajectory`, `Simplotopal.SimplotopalComplex.Trajectory.IsClosed`,
  `Simplotopal.SimplotopalComplex.IsGradientVectorField`: `𝒱`-trajectories and acyclicity.
- `Simplotopal.SimplotopalComplex.ExtTrajectory`,
  `Simplotopal.SimplotopalComplex.ExtTrajectory.weight`: extended trajectories and their signed
  incidence weights.
- `Simplotopal.SimplotopalComplex.ThomSmaleChain`,
  `Simplotopal.SimplotopalComplex.thomSmaleBoundary`,
  `Simplotopal.SimplotopalComplex.ThomSmaleHomology`: Thom--Smale chain groups, boundary operator,
  and homology.
- `Simplotopal.SimplotopalComplex.unperturbedContraction`: unperturbed special contraction onto
  critical cells.

## References

- R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, C. R. Math. Acad. Sci. Paris 340
  (2005), 867–872.
- F. Meunier, *Simplotopal maps and necklace splitting*, Discrete Math. 323 (2014), 14–26.
-/

@[expose] public section

noncomputable section

universe u v

namespace Simplotopal

namespace SimplotopalComplex

/-! ### 1. Discrete vector fields, critical cells, and trajectories -/

/-- A discrete vector field `𝒱` on a simplotopal complex `K` is a set of pairs `(σ, τ)` of
simplotopes in `K` such that `σ` is a facet of `τ` and each simplotope appears in at most one pair
of `𝒱`. -/
@[ext]
structure DiscreteVectorField {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V) where
  /-- The set of matched pairs `(σ, τ)`. -/
  pairs : Set (Simplotope V × Simplotope V)
  /-- Every matched lower cell belongs to `K`. -/
  mem_left : ∀ ⦃σ τ : Simplotope V⦄, (σ, τ) ∈ pairs → σ ∈ K
  /-- Every matched upper cell belongs to `K`. -/
  mem_right : ∀ ⦃σ τ : Simplotope V⦄, (σ, τ) ∈ pairs → τ ∈ K
  /-- Every matched pair consists of a facet and its parent simplotope. -/
  isFacet : ∀ ⦃σ τ : Simplotope V⦄, (σ, τ) ∈ pairs → σ.IsFacet τ
  /-- Each lower cell is matched with at most one upper cell. -/
  left_unique : ∀ ⦃σ τ₁ τ₂ : Simplotope V⦄, (σ, τ₁) ∈ pairs → (σ, τ₂) ∈ pairs → τ₁ = τ₂
  /-- Each upper cell is matched with at most one lower cell. -/
  right_unique : ∀ ⦃σ₁ σ₂ τ : Simplotope V⦄, (σ₁, τ) ∈ pairs → (σ₂, τ) ∈ pairs → σ₁ = σ₂
  /-- No simplotope appears as both a lower cell and an upper cell. -/
  disjoint_left_right : ∀ ⦃x y z : Simplotope V⦄, (x, y) ∈ pairs → (y, z) ∈ pairs → False

namespace DiscreteVectorField

variable {m : ℕ} {V : Fin m → Type u} {K : SimplotopalComplex V} (𝒱 : DiscreteVectorField K)

/-- If `(σ, τ) ∈ 𝒱.pairs` and `τ' ≠ τ`, then `(σ, τ') ∉ 𝒱.pairs`. -/
theorem not_mem_of_ne_right {σ τ τ' : Simplotope V} (h : (σ, τ) ∈ 𝒱.pairs) (hne : τ' ≠ τ) :
    (σ, τ') ∉ 𝒱.pairs :=
  fun h' ↦ hne (𝒱.left_unique h' h)

end DiscreteVectorField

/-- A simplotope `τ` is `𝒱`-critical if it appears in no pair of `𝒱`. -/
def IsCritical {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V)
    (𝒱 : DiscreteVectorField K) (τ : Simplotope V) : Prop :=
  (∀ σ : Simplotope V, (σ, τ) ∉ 𝒱.pairs) ∧ (∀ τ' : Simplotope V, (τ, τ') ∉ 𝒱.pairs)

/-- The `q`-dimensional `𝒱`-critical cells of `K`. -/
abbrev CritCell {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V)
    (𝒱 : DiscreteVectorField K) (q : ℕ) : Type u :=
  {τ : K.Cell q // IsCritical K 𝒱 τ.1}

/-- A `𝒱`-trajectory of length `len` in degree `q + 1`:
`τ_0, σ_1, τ_1, ..., σ_len, τ_len` with `(σ_{i+1}, τ_{i+1}) ∈ 𝒱`, `σ_{i+1} ≤ τ_i`, and
`(σ_{i+1}, τ_i) ∉ 𝒱`. -/
structure Trajectory {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V)
    (𝒱 : DiscreteVectorField K) (q : ℕ) where
  /-- Number of matched ascent steps in the trajectory. -/
  len : ℕ
  /-- Upper `(q + 1)`-cells `τ_0, ..., τ_len`. -/
  up : Fin (len + 1) → K.Cell (q + 1)
  /-- Lower `q`-cells `σ_1, ..., σ_len`. -/
  down : Fin len → K.Cell q
  /-- Each `down i` is matched upward with `up (i + 1)`. -/
  paired : ∀ i : Fin len, ((down i).1, (up i.succ).1) ∈ 𝒱.pairs
  /-- Each `down i` is a facet of `up i`. -/
  step_le : ∀ i : Fin len, (down i).1 ≤ (up i.castSucc).1
  /-- Each descent step `(down i, up i)` is not matched in `𝒱`. -/
  step_not_paired : ∀ i : Fin len, ((down i).1, (up i.castSucc).1) ∉ 𝒱.pairs

namespace Trajectory

variable {m : ℕ} {V : Fin m → Type u} {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
  {q : ℕ}

/-- A `𝒱`-trajectory is nontrivial when `0 < len`. -/
def IsNontrivial (P : Trajectory K 𝒱 q) : Prop :=
  0 < P.len

/-- A `𝒱`-trajectory is closed when `τ_0 = τ_r` for some index `r > 1`. -/
def IsClosed (P : Trajectory K 𝒱 q) : Prop :=
  ∃ r : Fin (P.len + 1), 1 < r.1 ∧ P.up 0 = P.up r

/-- Slice of a `𝒱`-trajectory from index `a` to index `b` (`a ≤ b`). -/
def slice (P : Trajectory K 𝒱 q) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.len) :
    Trajectory K 𝒱 q where
  len := b - a
  up i := P.up ⟨a + i.1, by omega⟩
  down i := P.down ⟨a + i.1, by omega⟩
  paired i := by
    have h1 : (⟨a + i.succ.1, by omega⟩ : Fin (P.len + 1)) =
        (⟨a + i.1, by omega⟩ : Fin P.len).succ := by ext; simp; omega
    rw [h1]
    exact P.paired ⟨a + i.1, by omega⟩
  step_le i := by
    have h1 : (⟨a + i.castSucc.1, by omega⟩ : Fin (P.len + 1)) =
        (⟨a + i.1, by omega⟩ : Fin P.len).castSucc := by ext; simp
    rw [h1]
    exact P.step_le ⟨a + i.1, by omega⟩
  step_not_paired i := by
    have h1 : (⟨a + i.castSucc.1, by omega⟩ : Fin (P.len + 1)) =
        (⟨a + i.1, by omega⟩ : Fin P.len).castSucc := by ext; simp
    rw [h1]
    exact P.step_not_paired ⟨a + i.1, by omega⟩

end Trajectory

/-- A discrete vector field `𝒱` is a gradient vector field when it admits no closed
`𝒱`-trajectories in any degree. -/
def IsGradientVectorField {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V)
    (𝒱 : DiscreteVectorField K) : Prop :=
  ∀ (q : ℕ) (P : Trajectory K 𝒱 q), ¬ P.IsClosed

/-- In a gradient vector field, the upper sequence `P.up` of every `𝒱`-trajectory is injective. -/
theorem IsGradientVectorField.up_injective {m : ℕ} {V : Fin m → Type u}
    {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K} (hgrad : IsGradientVectorField K 𝒱)
    {q : ℕ} (P : Trajectory K 𝒱 q) : Function.Injective P.up := by
  intro a b hab
  wlog hlt : a < b generalizing a b
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hab.symm hgt).symm
  exfalso
  have hne1 : b.1 ≠ a.1 + 1 := by
    intro h1
    have hbi : b = (⟨a.1, by omega⟩ : Fin P.len).succ := by ext; simp [h1]
    have hai : a = (⟨a.1, by omega⟩ : Fin P.len).castSucc := by ext; simp
    have hp := P.paired ⟨a.1, by omega⟩
    have hnp := P.step_not_paired ⟨a.1, by omega⟩
    have hup_eq : P.up (⟨a.1, by omega⟩ : Fin P.len).succ =
        P.up (⟨a.1, by omega⟩ : Fin P.len).castSucc := by
      rw [← hbi, ← hai, hab]
    rw [hup_eq] at hp
    exact hnp hp
  have hlen_gt : 1 < (P.slice a.1 b.1 (le_of_lt hlt) (Nat.le_of_lt_succ b.2)).len := by
    dsimp only [Trajectory.slice]; omega
  have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (P.len + 1)) = b := by
    ext; simp; omega
  refine hgrad q (P.slice a.1 b.1 (le_of_lt hlt) (Nat.le_of_lt_succ b.2))
    ⟨⟨b.1 - a.1, by dsimp only [Trajectory.slice]; omega⟩, hlen_gt, ?_⟩
  simpa [Trajectory.slice, hb_eq] using hab

/-- An extended `𝒱`-trajectory from `τ : K.Cell (q + 1)` to `σ : K.Cell q`:
a trajectory `τ = τ_0, σ_1, τ_1, ..., σ_len, τ_len` followed by an unmatched facet
`σ_{len+1} = σ` of `τ_len`. -/
@[ext]
structure ExtTrajectory {m : ℕ} {V : Fin m → Type u} (K : SimplotopalComplex V)
    (𝒱 : DiscreteVectorField K) (q : ℕ) (τ : K.Cell (q + 1)) (σ : K.Cell q) where
  /-- Number of matched ascent pairs in the extended trajectory. -/
  len : ℕ
  /-- Upper `(q + 1)`-cells `τ_0, ..., τ_len`. -/
  up : Fin (len + 1) → K.Cell (q + 1)
  /-- Lower `q`-cells `σ_1, ..., σ_{len + 1}`. -/
  down : Fin (len + 1) → K.Cell q
  /-- Initial cell equals `τ`. -/
  up_zero : up 0 = τ
  /-- Terminal cell equals `σ`. -/
  down_last : down ⟨len, Nat.lt_succ_self len⟩ = σ
  /-- Each `down i` (`i < len`) is matched upward with `up (i + 1)`. -/
  paired : ∀ i : Fin len, ((down i.castSucc).1, (up i.succ).1) ∈ 𝒱.pairs
  /-- Each `down i` (`i ≤ len`) is a facet of `up i`. -/
  step_le : ∀ i : Fin (len + 1), (down i).1 ≤ (up i).1
  /-- Each descent step `(down i, up i)` is unmatched in `𝒱`. -/
  step_not_paired : ∀ i : Fin (len + 1), ((down i).1, (up i).1) ∉ 𝒱.pairs

namespace ExtTrajectory

variable {m : ℕ} {V : Fin m → Type u} {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
  {q : ℕ} {τ : K.Cell (q + 1)} {σ : K.Cell q}

/-- Underlying `𝒱`-trajectory obtained by forgetting the terminal cell `σ_{len+1}`. -/
def toTrajectory (P : ExtTrajectory K 𝒱 q τ σ) : Trajectory K 𝒱 q where
  len := P.len
  up := P.up
  down i := P.down i.castSucc
  paired := P.paired
  step_le i := P.step_le i.castSucc
  step_not_paired i := P.step_not_paired i.castSucc

/-- Incidence weight `w(P) ∈ ℤ` of an extended `𝒱`-trajectory `P`:
`(∏_{i=0}^{k-1} (-1) ⟨τ_i, σ_{i+1}⟩ ⟨τ_{i+1}, σ_{i+1}⟩) ⟨τ_k, σ_{k+1}⟩`. -/
def weight [∀ j, LinearOrder (V j)] (P : ExtTrajectory K 𝒱 q τ σ) : ℤ :=
  (∏ i : Fin P.len,
    (-1 : ℤ) * Simplotope.incidence (P.up i.castSucc).1 (P.down i.castSucc).1 *
      Simplotope.incidence (P.up i.succ).1 (P.down i.castSucc).1) *
    Simplotope.incidence (P.up ⟨P.len, Nat.lt_succ_self P.len⟩).1
      (P.down ⟨P.len, Nat.lt_succ_self P.len⟩).1

/-- Definitional formula for `ExtTrajectory.weight`. -/
theorem weight_def [∀ j, LinearOrder (V j)] (P : ExtTrajectory K 𝒱 q τ σ) :
    P.weight =
      (∏ i : Fin P.len,
        (-1 : ℤ) * Simplotope.incidence (P.up i.castSucc).1 (P.down i.castSucc).1 *
          Simplotope.incidence (P.up i.succ).1 (P.down i.castSucc).1) *
        Simplotope.incidence (P.up ⟨P.len, Nat.lt_succ_self P.len⟩).1
          (P.down ⟨P.len, Nat.lt_succ_self P.len⟩).1 := rfl

/-- On a finite simplotopal complex, the set of extended `𝒱`-trajectories between any two cells
is finite whenever `𝒱` is a gradient vector field. -/
theorem finite_of_finite (hfin : K.faces.Finite) (hgrad : IsGradientVectorField K 𝒱) :
    Finite (ExtTrajectory K 𝒱 q τ σ) := by
  classical
  have : Finite (K.Cell (q + 1)) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hx ↦ hx.1).to_subtype
  have : Finite (K.Cell q) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
  let _ : Fintype (K.Cell (q + 1)) := Fintype.ofFinite _
  let N := Fintype.card (K.Cell (q + 1))
  let enc (P : ExtTrajectory K 𝒱 q τ σ) :
      Σ n : Fin N, (Fin (n.1 + 1) → K.Cell (q + 1)) × (Fin (n.1 + 1) → K.Cell q) :=
    have hlt : P.len < N := by
      have hinj := hgrad.up_injective P.toTrajectory
      have hcard := Fintype.card_le_of_injective P.up hinj
      rw [Fintype.card_fin] at hcard
      omega
    ⟨⟨P.len, hlt⟩, P.up, P.down⟩
  refine Finite.of_injective enc fun P Q heq ↦ ?_
  rcases P with ⟨plen, pup, pdown, pup0, pdlast, ppaired, pstep, pnp⟩
  rcases Q with ⟨qlen, qup, qdown, qup0, qdlast, qpaired, qstep, qnp⟩
  simp only [enc, Sigma.mk.inj_iff] at heq
  obtain ⟨h1, h2⟩ := heq
  have hlen : plen = qlen := Fin.ext_iff.mp h1
  subst hlen
  obtain ⟨hup, hdown⟩ := Prod.mk.inj (eq_of_heq h2)
  subst hup hdown
  rfl

end ExtTrajectory

/-! ### 2. Thom--Smale chain complex and unperturbed matching contraction -/

section ThomSmale

variable {m : ℕ} {V : Fin m → Type u} [∀ j, LinearOrder (V j)]
  (K : SimplotopalComplex V) (𝒱 : DiscreteVectorField K)

/-- `q`-th Thom--Smale chain group `ℂ_q^𝒱(K; R)`, the free `R`-module on `K.CritCell 𝒱 q`. -/
abbrev ThomSmaleChain (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.CritCell 𝒱 q →₀ R

/-- Cell index family for the outgoing Thom--Smale boundary in degree `q`. -/
def ThomSmalePrevCell : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | q + 1 => K.CritCell 𝒱 q

/-- Target module family for the outgoing Thom--Smale boundary in degree `q`. -/
abbrev ThomSmalePrevChain (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.ThomSmalePrevCell 𝒱 q →₀ R

/-- `(q + 1)`-th Thom--Smale boundary operator `∂_{q+1}^𝒱` summing trajectory weights between
critical cells. -/
def thomSmaleBoundary (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) :
    K.ThomSmaleChain 𝒱 R (q + 1) →ₗ[R] K.ThomSmaleChain 𝒱 R q :=
  have : Finite (K.Cell q) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
  let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
  Finsupp.linearCombination R fun τ : K.CritCell 𝒱 (q + 1) ↦
    ∑ σ : K.CritCell 𝒱 q,
      have : Finite (ExtTrajectory K 𝒱 q τ.1 σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
      let _ : Fintype (ExtTrajectory K 𝒱 q τ.1 σ.1) := Fintype.ofFinite _
      (∑ P : ExtTrajectory K 𝒱 q τ.1 σ.1, (P.weight : R)) • Finsupp.single σ 1

/-- Evaluation of `K.thomSmaleBoundary` on a critical basis element. -/
@[simp]
theorem thomSmaleBoundary_single (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) (τ : K.CritCell 𝒱 (q + 1)) :
    K.thomSmaleBoundary 𝒱 R hfin hgrad q (Finsupp.single τ 1) =
      have : Finite (K.Cell q) :=
        (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
      let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
      ∑ σ : K.CritCell 𝒱 q,
        have : Finite (ExtTrajectory K 𝒱 q τ.1 σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
        let _ : Fintype (ExtTrajectory K 𝒱 q τ.1 σ.1) := Fintype.ofFinite _
        (∑ P : ExtTrajectory K 𝒱 q τ.1 σ.1, (P.weight : R)) • Finsupp.single σ 1 := by
  simp only [thomSmaleBoundary, Finsupp.linearCombination_single, one_smul]

/-- Outgoing Thom--Smale boundary map in degree `q`. -/
def thomSmaleOutBoundary (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) :
    (q : ℕ) → K.ThomSmaleChain 𝒱 R q →ₗ[R] K.ThomSmalePrevChain 𝒱 R q
  | 0 => 0
  | q + 1 => K.thomSmaleBoundary 𝒱 R hfin hgrad q

/-- Outgoing Thom--Smale boundary in degree `0` vanishes. -/
@[simp]
theorem thomSmaleOutBoundary_zero (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) :
    K.thomSmaleOutBoundary 𝒱 R hfin hgrad 0 = 0 := rfl

/-- Outgoing Thom--Smale boundary in degree `q + 1` is `K.thomSmaleBoundary`. -/
@[simp]
theorem thomSmaleOutBoundary_succ (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) :
    K.thomSmaleOutBoundary 𝒱 R hfin hgrad (q + 1) =
      K.thomSmaleBoundary 𝒱 R hfin hgrad q := rfl

/-- Concrete `q`-th Thom--Smale homology module `ℍ_q^𝒱(K; R)` over a ring `R`. -/
abbrev ThomSmaleHomology (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) : Type (max u v) :=
  LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q) ⧸
    (LinearMap.range (K.thomSmaleBoundary 𝒱 R hfin hgrad q)).comap
      (LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q)).subtype

/-- Total simplotopal chain module `⨁_q ℂ_q(K; R)`. -/
abbrev TotalChain (R : Type v) [Semiring R] : Type (max u v) :=
  (Σ q : ℕ, K.Cell q) →₀ R

/-- Total Thom--Smale chain module `⨁_q ℂ_q^𝒱(K; R)`. -/
abbrev TotalThomSmaleChain (R : Type v) [Semiring R] : Type (max u v) :=
  (Σ q : ℕ, K.CritCell 𝒱 q) →₀ R

/-- Total simplotopal differential on `K.TotalChain R`. -/
def totalBoundary (R : Type v) [Ring R] : Module.End R (K.TotalChain R) :=
  Finsupp.linearCombination R fun x : Σ q : ℕ, K.Cell q ↦
    match x with
    | ⟨0, _⟩ => 0
    | ⟨q + 1, τ⟩ =>
      (K.boundary R q (Finsupp.single τ 1)).mapDomain fun σ ↦ ⟨q, σ⟩

/-- Evaluation of `K.totalBoundary` on a basis element of degree `0`. -/
@[simp]
theorem totalBoundary_single_zero (R : Type v) [Ring R] (σ : K.Cell 0) :
    K.totalBoundary R (Finsupp.single ⟨0, σ⟩ 1) = 0 := by
  simp only [totalBoundary, Finsupp.linearCombination_single, one_smul]

/-- Evaluation of `K.totalBoundary` on a basis element of degree `q + 1`. -/
@[simp]
theorem totalBoundary_single_succ (R : Type v) [Ring R] (q : ℕ) (τ : K.Cell (q + 1)) :
    K.totalBoundary R (Finsupp.single ⟨q + 1, τ⟩ 1) =
      ∑ σ ∈ K.facetCells τ, (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single ⟨q, σ⟩ 1 := by
  classical
  simp only [totalBoundary, Finsupp.linearCombination_single, one_smul, boundary_single]
  induction (K.facetCells τ) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simpa [Finsupp.mapDomain_add, Finsupp.mapDomain_single] using ih

/-- Total Thom--Smale differential on `K.TotalThomSmaleChain 𝒱 R`. -/
def totalThomSmaleBoundary (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) : Module.End R (K.TotalThomSmaleChain 𝒱 R) :=
  Finsupp.linearCombination R fun x : Σ q : ℕ, K.CritCell 𝒱 q ↦
    match x with
    | ⟨0, _⟩ => 0
    | ⟨q + 1, τ⟩ =>
      (K.thomSmaleBoundary 𝒱 R hfin hgrad q (Finsupp.single τ 1)).mapDomain fun σ ↦ ⟨q, σ⟩

/-- Evaluation of `K.totalThomSmaleBoundary` on a critical basis element of degree `0`. -/
@[simp]
theorem totalThomSmaleBoundary_single_zero (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (σ : K.CritCell 𝒱 0) :
    K.totalThomSmaleBoundary 𝒱 R hfin hgrad (Finsupp.single ⟨0, σ⟩ 1) = 0 := by
  simp only [totalThomSmaleBoundary, Finsupp.linearCombination_single, one_smul]

/-- Evaluation of `K.totalThomSmaleBoundary` on a critical basis element of degree `q + 1`. -/
@[simp]
theorem totalThomSmaleBoundary_single_succ (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) (τ : K.CritCell 𝒱 (q + 1)) :
    K.totalThomSmaleBoundary 𝒱 R hfin hgrad (Finsupp.single ⟨q + 1, τ⟩ 1) =
      have : Finite (K.Cell q) :=
        (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
      let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
      ∑ σ : K.CritCell 𝒱 q,
        have : Finite (ExtTrajectory K 𝒱 q τ.1 σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
        let _ : Fintype (ExtTrajectory K 𝒱 q τ.1 σ.1) := Fintype.ofFinite _
        (∑ P : ExtTrajectory K 𝒱 q τ.1 σ.1, (P.weight : R)) • Finsupp.single ⟨q, σ⟩ 1 := by
  have h1 : K.totalThomSmaleBoundary 𝒱 R hfin hgrad (Finsupp.single ⟨q + 1, τ⟩ 1) =
      Finsupp.lmapDomain R R (fun σ : K.CritCell 𝒱 q ↦ (⟨q, σ⟩ : Σ d : ℕ, K.CritCell 𝒱 d))
        (K.thomSmaleBoundary 𝒱 R hfin hgrad q (Finsupp.single τ 1)) := by
    simp only [totalThomSmaleBoundary, Finsupp.linearCombination_single, one_smul,
      Finsupp.lmapDomain_apply]
  rw [h1, thomSmaleBoundary_single, map_sum]
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Differential on `K.TotalChain R` recording only matched pairs of `𝒱`. -/
def matchingDiff (R : Type v) [Ring R] : Module.End R (K.TotalChain R) :=
  Finsupp.linearCombination R fun x : Σ q : ℕ, K.Cell q ↦
    match x with
    | ⟨0, _⟩ => 0
    | ⟨q + 1, τ⟩ =>
      by
        classical
        exact if h : ∃ σ : K.Cell q, (σ.1, τ.1) ∈ 𝒱.pairs then
          let σ := Classical.choose h
          (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single ⟨q, σ⟩ 1
        else 0

/-- Evaluation of `K.matchingDiff` on a basis element of degree `0`. -/
@[simp]
theorem matchingDiff_single_zero (R : Type v) [Ring R] (σ : K.Cell 0) :
    K.matchingDiff 𝒱 R (Finsupp.single ⟨0, σ⟩ 1) = 0 := by
  simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]

/-- Evaluation of `K.matchingDiff` on a basis element of degree `q + 1`. -/
@[simp]
theorem matchingDiff_single_succ (R : Type v) [Ring R] (q : ℕ) (τ : K.Cell (q + 1)) :
    K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1) =
      by
        classical
        exact if h : ∃ σ : K.Cell q, (σ.1, τ.1) ∈ 𝒱.pairs then
          let σ := Classical.choose h
          (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single ⟨q, σ⟩ 1
        else 0 := by
  simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]

/-- Contracting homotopy on `K.TotalChain R` ascending along matched pairs of `𝒱`. -/
def matchingHomotopy (R : Type v) [Ring R] : Module.End R (K.TotalChain R) :=
  Finsupp.linearCombination R fun x : Σ q : ℕ, K.Cell q ↦
    by
      classical
      exact if h : ∃ τ : K.Cell (x.1 + 1), (x.2.1, τ.1) ∈ 𝒱.pairs then
        let τ := Classical.choose h
        (Simplotope.incidence τ.1 x.2.1 : R) • Finsupp.single ⟨x.1 + 1, τ⟩ 1
      else 0

/-- Evaluation of `K.matchingHomotopy` on a basis element. -/
@[simp]
theorem matchingHomotopy_single (R : Type v) [Ring R] (q : ℕ) (σ : K.Cell q) :
    K.matchingHomotopy 𝒱 R (Finsupp.single ⟨q, σ⟩ 1) =
      by
        classical
        exact if h : ∃ τ : K.Cell (q + 1), (σ.1, τ.1) ∈ 𝒱.pairs then
          let τ := Classical.choose h
          (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single ⟨q + 1, τ⟩ 1
        else 0 := by
  simp only [matchingHomotopy, Finsupp.linearCombination_single, one_smul]

/-- Canonical inclusion of `𝒱`-critical chains into total simplotopal chains. -/
def critIncl (R : Type v) [Ring R] :
    K.TotalThomSmaleChain 𝒱 R →ₗ[R] K.TotalChain R :=
  Finsupp.linearCombination R fun x ↦ Finsupp.single ⟨x.1, x.2.1⟩ 1

omit [∀ j, LinearOrder (V j)] in
/-- Evaluation of `K.critIncl` on a critical basis element. -/
@[simp]
theorem critIncl_single (R : Type v) [Ring R] (q : ℕ) (σ : K.CritCell 𝒱 q) :
    K.critIncl 𝒱 R (Finsupp.single ⟨q, σ⟩ 1) = Finsupp.single ⟨q, σ.1⟩ 1 := by
  simp only [critIncl, Finsupp.linearCombination_single, one_smul]

/-- Canonical projection of total simplotopal chains onto `𝒱`-critical chains. -/
def critProj (R : Type v) [Ring R] :
    K.TotalChain R →ₗ[R] K.TotalThomSmaleChain 𝒱 R :=
  Finsupp.linearCombination R fun x ↦
    by
      classical
      exact if h : IsCritical K 𝒱 x.2.1 then Finsupp.single ⟨x.1, ⟨x.2, h⟩⟩ 1 else 0

omit [∀ j, LinearOrder (V j)] in
/-- Evaluation of `K.critProj` on a basis element. -/
@[simp]
theorem critProj_single (R : Type v) [Ring R] (q : ℕ) (σ : K.Cell q) :
    K.critProj 𝒱 R (Finsupp.single ⟨q, σ⟩ 1) =
      by
        classical
        exact if h : IsCritical K 𝒱 σ.1 then Finsupp.single ⟨q, ⟨σ, h⟩⟩ 1 else 0 := by
  simp only [critProj, Finsupp.linearCombination_single, one_smul]

/-- The incidence number of any matched pair `(a, b) ∈ 𝒱.pairs` squares to `1`. -/
theorem incidence_sq_eq_one {a b : Simplotope V} (h : (a, b) ∈ 𝒱.pairs) :
    Simplotope.incidence b a * Simplotope.incidence b a = 1 := by
  obtain ⟨j, v, hv, hcard, rfl⟩ := Simplotope.isFacet_iff_exists_eraseVertex.mp (𝒱.isFacet h)
  rw [Simplotope.incidence_eraseVertex, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Unperturbed special contraction from `(K.TotalChain R, matchingDiff)` onto the zero-differential
critical chain module `K.TotalThomSmaleChain 𝒱 R`. -/
def unperturbedContraction (R : Type v) [Ring R] :
    TauCeti.LinearSpecialContraction (K.matchingDiff 𝒱 R)
      (0 : Module.End R (K.TotalThomSmaleChain 𝒱 R)) where
  incl := K.critIncl 𝒱 R
  proj := K.critProj 𝒱 R
  homotopy := K.matchingHomotopy 𝒱 R
  dM_comp_incl := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    rcases x with ⟨q, c⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, critIncl, Finsupp.linearCombination_single, one_smul]
    cases q with
    | zero => simp [matchingDiff]
    | succ n =>
      have hn : ¬ ∃ σ : K.Cell n, (σ.1, c.1.1) ∈ 𝒱.pairs := fun ⟨σ, hσ⟩ ↦ c.2.1 σ.1 hσ
      simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]
      rw [dite_eq_right hn, map_zero]
  proj_comp_dM := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    rcases x with ⟨q, c⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply]
    cases q with
    | zero => simp [matchingDiff]
    | succ n =>
      simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]
      split_ifs with h
      · set σ := Classical.choose h
        have hσ : (σ.1, c.1) ∈ 𝒱.pairs := Classical.choose_spec h
        have hnc : ¬ IsCritical K 𝒱 σ.1 := fun hc ↦ hc.2 c.1 hσ
        simp only [map_smul, critProj, Finsupp.linearCombination_single, one_smul]
        rw [dite_eq_right hnc, smul_zero]
      · simp
  proj_comp_incl := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      critIncl, critProj, Finsupp.linearCombination_single, one_smul]
    rw [dite_eq_left x.2.2]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    rcases x with ⟨q, c⟩
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    by_cases hcrit : IsCritical K 𝒱 c.1
    · have hn1 : ¬ ∃ τ : K.Cell (q + 1), (c.1, τ.1) ∈ 𝒱.pairs :=
        fun ⟨τ, hτ⟩ ↦ hcrit.2 τ.1 hτ
      have hh : K.matchingHomotopy 𝒱 R (Finsupp.single ⟨q, c⟩ 1) = 0 := by
        simp only [matchingHomotopy, Finsupp.linearCombination_single, one_smul]
        rw [dite_eq_right hn1]
      have hd : K.matchingDiff 𝒱 R (Finsupp.single ⟨q, c⟩ 1) = 0 := by
        cases q with
        | zero => simp [matchingDiff]
        | succ n =>
          have hn2 : ¬ ∃ σ : K.Cell n, (σ.1, c.1) ∈ 𝒱.pairs := fun ⟨σ, hσ⟩ ↦ hcrit.1 σ.1 hσ
          simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]
          rw [dite_eq_right hn2]
      have hip : K.critIncl 𝒱 R (K.critProj 𝒱 R (Finsupp.single ⟨q, c⟩ 1)) =
          Finsupp.single ⟨q, c⟩ 1 := by
        simp only [critProj, Finsupp.linearCombination_single, one_smul]
        rw [dite_eq_left hcrit]
        simp [critIncl]
      rw [hh, hd, map_zero, map_zero, add_zero, hip, sub_self]
    · simp only [IsCritical, not_and_or, not_forall, not_not] at hcrit
      rcases hcrit with ⟨σ₀, hσ₀⟩ | ⟨τ₀, hτ₀⟩
      · cases q with
        | zero =>
          have hdim := (𝒱.isFacet hσ₀).2
          have hc0 := c.2.2
          omega
        | succ n =>
          have hdim_σ : σ₀.dim = n := by
            have := (𝒱.isFacet hσ₀).2; have := c.2.2; omega
          let σ : K.Cell n := ⟨σ₀, 𝒱.mem_left hσ₀, hdim_σ⟩
          have hex : ∃ σ' : K.Cell n, (σ'.1, c.1) ∈ 𝒱.pairs := ⟨σ, hσ₀⟩
          have hchoose : Classical.choose hex = σ :=
            Subtype.ext (𝒱.right_unique (Classical.choose_spec hex) hσ₀)
          have hncrit : ¬ IsCritical K 𝒱 c.1 := fun hc ↦ hc.1 σ₀ hσ₀
          have hnup : ¬ ∃ τ : K.Cell (n + 2), (c.1, τ.1) ∈ 𝒱.pairs :=
            fun ⟨τ, hτ⟩ ↦ 𝒱.disjoint_left_right hσ₀ hτ
          have hex_up : ∃ τ : K.Cell (n + 1), (σ.1, τ.1) ∈ 𝒱.pairs := ⟨c, hσ₀⟩
          have hchoose_up : Classical.choose hex_up = c :=
            Subtype.ext (𝒱.left_unique (Classical.choose_spec hex_up) hσ₀)
          have hsq : ((Simplotope.incidence c.1 σ.1 : ℤ) : R) *
              ((Simplotope.incidence c.1 σ.1 : ℤ) : R) = 1 := by
            calc
              ((Simplotope.incidence c.1 σ.1 : ℤ) : R) *
                  ((Simplotope.incidence c.1 σ.1 : ℤ) : R)
                = ((Simplotope.incidence c.1 σ.1 * Simplotope.incidence c.1 σ.1 : ℤ) : R) := by
                  push_cast; rfl
              _ = ((1 : ℤ) : R) := by rw [K.incidence_sq_eq_one 𝒱 hσ₀]
              _ = 1 := Int.cast_one
          have hh : K.matchingHomotopy 𝒱 R (Finsupp.single ⟨n + 1, c⟩ 1) = 0 := by
            simp only [matchingHomotopy, Finsupp.linearCombination_single, one_smul]
            rw [dite_eq_right hnup]
          have hd : K.matchingDiff 𝒱 R (Finsupp.single ⟨n + 1, c⟩ 1) =
              (Simplotope.incidence c.1 σ.1 : R) • Finsupp.single ⟨n, σ⟩ 1 := by
            simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]
            rw [dite_eq_left hex, hchoose]
          have hhd : K.matchingHomotopy 𝒱 R
              ((Simplotope.incidence c.1 σ.1 : R) • Finsupp.single ⟨n, σ⟩ 1) =
              Finsupp.single ⟨n + 1, c⟩ 1 := by
            simp only [map_smul, matchingHomotopy, Finsupp.linearCombination_single, one_smul]
            rw [dite_eq_left hex_up, hchoose_up, smul_smul, hsq, one_smul]
          have hip : K.critIncl 𝒱 R (K.critProj 𝒱 R (Finsupp.single ⟨n + 1, c⟩ 1)) = 0 := by
            simp only [critProj, Finsupp.linearCombination_single, one_smul]
            rw [dite_eq_right hncrit, map_zero]
          rw [hh, map_zero, zero_add, hd, hhd, hip, sub_zero]
      · have hdim_τ : τ₀.dim = q + 1 := by
          have := (𝒱.isFacet hτ₀).2; have := c.2.2; omega
        let τ : K.Cell (q + 1) := ⟨τ₀, 𝒱.mem_right hτ₀, hdim_τ⟩
        have hex : ∃ τ' : K.Cell (q + 1), (c.1, τ'.1) ∈ 𝒱.pairs := ⟨τ, hτ₀⟩
        have hchoose : Classical.choose hex = τ :=
          Subtype.ext (𝒱.left_unique (Classical.choose_spec hex) hτ₀)
        have hncrit : ¬ IsCritical K 𝒱 c.1 := fun hc ↦ hc.2 τ₀ hτ₀
        have hex_down : ∃ σ : K.Cell q, (σ.1, τ.1) ∈ 𝒱.pairs := ⟨c, hτ₀⟩
        have hchoose_down : Classical.choose hex_down = c :=
          Subtype.ext (𝒱.right_unique (Classical.choose_spec hex_down) hτ₀)
        have hsq : ((Simplotope.incidence τ.1 c.1 : ℤ) : R) *
            ((Simplotope.incidence τ.1 c.1 : ℤ) : R) = 1 := by
          calc
            ((Simplotope.incidence τ.1 c.1 : ℤ) : R) *
                ((Simplotope.incidence τ.1 c.1 : ℤ) : R)
              = ((Simplotope.incidence τ.1 c.1 * Simplotope.incidence τ.1 c.1 : ℤ) : R) := by
                push_cast; rfl
            _ = ((1 : ℤ) : R) := by rw [K.incidence_sq_eq_one 𝒱 hτ₀]
            _ = 1 := Int.cast_one
        have hd : K.matchingDiff 𝒱 R (Finsupp.single ⟨q, c⟩ 1) = 0 := by
          cases q with
          | zero => simp [matchingDiff]
          | succ n =>
            have hndown : ¬ ∃ σ : K.Cell n, (σ.1, c.1) ∈ 𝒱.pairs :=
              fun ⟨σ, hσ⟩ ↦ 𝒱.disjoint_left_right hσ hτ₀
            simp only [matchingDiff, Finsupp.linearCombination_single, one_smul]
            rw [dite_eq_right hndown]
        have hh : K.matchingHomotopy 𝒱 R (Finsupp.single ⟨q, c⟩ 1) =
            (Simplotope.incidence τ.1 c.1 : R) • Finsupp.single ⟨q + 1, τ⟩ 1 := by
          simp only [matchingHomotopy, Finsupp.linearCombination_single, one_smul]
          rw [dite_eq_left hex, hchoose]
        have hdh : K.matchingDiff 𝒱 R
            ((Simplotope.incidence τ.1 c.1 : R) • Finsupp.single ⟨q + 1, τ⟩ 1) =
            Finsupp.single ⟨q, c⟩ 1 := by
          simp only [map_smul, matchingDiff, Finsupp.linearCombination_single, one_smul]
          rw [dite_eq_left hex_down, hchoose_down, smul_smul, hsq, one_smul]
        have hip : K.critIncl 𝒱 R (K.critProj 𝒱 R (Finsupp.single ⟨q, c⟩ 1)) = 0 := by
          simp only [critProj, Finsupp.linearCombination_single, one_smul]
          rw [dite_eq_right hncrit, map_zero]
        rw [hh, hdh, hd, map_zero, add_zero, hip, sub_zero]
  homotopy_comp_incl := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    have hn : ¬ ∃ τ : K.Cell (x.1 + 1), (x.2.1.1, τ.1) ∈ 𝒱.pairs :=
      fun ⟨τ, hτ⟩ ↦ x.2.2.2 τ.1 hτ
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, critIncl, matchingHomotopy, Finsupp.linearCombination_single, one_smul]
    rw [dite_eq_right hn]
  proj_comp_homotopy := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, matchingHomotopy, Finsupp.linearCombination_single, one_smul]
    split_ifs with h
    · set τ := Classical.choose h
      have hτ : (x.2.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec h
      have hncrit : ¬ IsCritical K 𝒱 τ.1 := fun hc ↦ hc.1 x.2.1 hτ
      simp only [map_smul, critProj, Finsupp.linearCombination_single, one_smul]
      rw [dite_eq_right hncrit, smul_zero]
    · simp
  homotopy_comp_homotopy := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, matchingHomotopy, Finsupp.linearCombination_single, one_smul]
    split_ifs with h
    · set τ := Classical.choose h
      have hτ : (x.2.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec h
      have hn : ¬ ∃ τ' : K.Cell (x.1 + 1 + 1), (τ.1, τ'.1) ∈ 𝒱.pairs :=
        fun ⟨τ', hτ'⟩ ↦ 𝒱.disjoint_left_right hτ hτ'
      simp only [map_smul, Finsupp.linearCombination_single, one_smul]
      rw [dite_eq_right hn, smul_zero]
    · simp

/-- Inclusion component of `K.unperturbedContraction`. -/
@[simp]
theorem unperturbedContraction_incl (R : Type v) [Ring R] :
    (K.unperturbedContraction 𝒱 R).incl = K.critIncl 𝒱 R := rfl

/-- Projection component of `K.unperturbedContraction`. -/
@[simp]
theorem unperturbedContraction_proj (R : Type v) [Ring R] :
    (K.unperturbedContraction 𝒱 R).proj = K.critProj 𝒱 R := rfl

/-- Homotopy component of `K.unperturbedContraction`. -/
@[simp]
theorem unperturbedContraction_homotopy (R : Type v) [Ring R] :
    (K.unperturbedContraction 𝒱 R).homotopy = K.matchingHomotopy 𝒱 R := rfl

end ThomSmale

end SimplotopalComplex

end Simplotopal
