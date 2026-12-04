module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricGraph

/-!
# Curve-Graph Extensions for Strong-to-Raw BBF Projections

Given a connected curve-graph model `(V, Γ)` in `Type u`, equivalence-class labels `C : Type u`
with an injective ordering `ord : C → ℕ`, attachment targets `img : C → V`, leg length `R ≥ 2`,
bridge weights `w : C → C → ℕ`, and threshold `K'`, this module constructs the graph extension
`Metric.strongBBFExtGraph Γ img` on `Metric.StrongBBFExtVertex V C ord w K' R`:

1. **Extension vertex set and graph (`Metric.StrongBBFExtVertex`, `Metric.strongBBFExtGraph`)**:
   - Attaches one terminal `vc c` per class `c : C`, joined by a length-`R` leg `leg c k` to
     `base (img c)` and by a length-`w c₁ c₂` bridge path `bridge c₁ c₂ h k` whenever
     `ord c₁ < ord c₂` and `w c₁ c₂ ≤ K'`.
2. **Connectivity, isometric base embedding, and threshold equivalence**:
   - `Metric.connected_strongBBFExtGraph`: connectivity whenever `Γ.Connected` and `2 ≤ R`.
   - `Metric.dist_base_strongBBFExtGraph`: exact isometric embedding of `(V, Γ.dist)` on `base`
     vertices whenever `(Γ.dist (img a) (img b) : ℝ) ≤ w a b`.
   - `Metric.dist_vc_base_le_strongBBFExtGraph`, `Metric.dist_proj_base_le_strongBBFExtGraph`:
     distance bounds to `base` and retraction `StrongBBFExtVertex.proj`.
   - `Metric.isRoughIsometricEmbedding_strongBBFExtVertex_proj`: `(2 * (K' + R))`-rough isometric
     embedding of `(StrongBBFExtVertex V C ord w K' R, dist)` into `(V, Γ.dist)`.
   - `Metric.dist_vc_strongBBFExtGraph_le` and `Metric.dist_vc_strongBBFExtGraph_le_iff`:
     exact threshold equivalence `Γ'.dist (.vc c₁) (.vc c₂) ≤ K' ↔ w c₁ c₂ ≤ K'`.

## Main declarations

- `Metric.StrongBBFExtVertex`, `Metric.StrongBBFExtVertex.proj`,
  `Metric.StrongBBFExtVertex.proj_base`, `Metric.StrongBBFExtVertex.proj_vc`,
  `Metric.StrongBBFExtVertex.proj_leg`, `Metric.StrongBBFExtVertex.proj_bridge`,
  `Metric.countable_strongBBFExtVertex`, `Metric.strongBBFExtGraph`,
  `Metric.strongBBFExtGraph_adj_base_base`, `Metric.strongBBFExtGraph_adj_base_leg`,
  `Metric.strongBBFExtGraph_adj_leg_leg`, `Metric.strongBBFExtGraph_adj_leg_vc`,
  `Metric.strongBBFExtGraph_adj_vc_bridge`, `Metric.strongBBFExtGraph_adj_bridge_bridge`,
  `Metric.not_strongBBFExtGraph_adj_vc_vc`, `Metric.not_strongBBFExtGraph_adj_base_vc`,
  `Metric.not_strongBBFExtGraph_adj_base_bridge`,
  `Metric.not_strongBBFExtGraph_adj_leg_bridge`,
  `Metric.connected_strongBBFExtGraph`, `Metric.dist_base_strongBBFExtGraph`,
  `Metric.dist_vc_base_le_strongBBFExtGraph`, `Metric.dist_proj_base_le_strongBBFExtGraph`,
  `Metric.isRoughIsometricEmbedding_strongBBFExtVertex_proj`,
  `Metric.dist_vc_strongBBFExtGraph_le`, `Metric.dist_vc_strongBBFExtGraph_le_iff`
-/

@[expose] public section

open Set

namespace Metric

section InterpHelpers

private lemma abs_min_sub_min_le {x₁ y₁ x₂ y₂ B : ℝ} (hx : |x₁ - x₂| ≤ B) (hy : |y₁ - y₂| ≤ B) :
    |min x₁ y₁ - min x₂ y₂| ≤ B := by
  obtain ⟨hx1, hx2⟩ := abs_sub_le_iff.mp hx
  obtain ⟨hy1, hy2⟩ := abs_sub_le_iff.mp hy
  rcases le_total x₁ y₁ with h1 | h1 <;> rcases le_total x₂ y₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_interp_zero {a b : ℝ} {N : ℕ} (hN : 2 ≤ N) (hab : |b - a| ≤ (N : ℝ)) :
    |a - (a + ((0 : ℕ) + 1 : ℝ) / (N : ℝ) * (b - a))| ≤ 1 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Nat.cast_zero, zero_add, sub_add_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_pos one_pos, abs_of_pos hNp, one_div]
  calc
    (N : ℝ)⁻¹ * |b - a| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hNp.le)
    _ = 1 := inv_mul_cancel₀ hNp.ne'

private lemma abs_interp_step {a b : ℝ} {N k₁ k₂ : ℕ} (hN : 2 ≤ N) (hk : k₂ = k₁ + 1)
    (hab : |b - a| ≤ (N : ℝ)) :
    |(a + ((k₁ : ℝ) + 1) / (N : ℝ) * (b - a)) -
      (a + ((k₂ : ℝ) + 1) / (N : ℝ) * (b - a))| ≤ 1 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  have hdiff : (a + ((k₁ : ℝ) + 1) / (N : ℝ) * (b - a)) -
      (a + ((k₂ : ℝ) + 1) / (N : ℝ) * (b - a)) = -(((N : ℝ)⁻¹) * (b - a)) := by
    rw [hk]; push_cast; ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNp.le)]
  calc
    (N : ℝ)⁻¹ * |b - a| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hNp.le)
    _ = 1 := inv_mul_cancel₀ hNp.ne'

private lemma abs_interp_end {a b : ℝ} {N k : ℕ} (hN : 2 ≤ N) (hk : k + 2 = N)
    (hab : |b - a| ≤ (N : ℝ)) :
    |(a + ((k : ℝ) + 1) / (N : ℝ) * (b - a)) - b| ≤ 1 := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  have hNk : (N : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hk.symm
  have hdiff : (a + ((k : ℝ) + 1) / (N : ℝ) * (b - a)) - b = -(((N : ℝ)⁻¹) * (b - a)) := by
    have : ((k : ℝ) + 1) / (N : ℝ) - 1 = -(N : ℝ)⁻¹ := by
      field_simp [hNp.ne']
      linarith [hNk]
    calc
      (a + ((k : ℝ) + 1) / (N : ℝ) * (b - a)) - b
          = (((k : ℝ) + 1) / (N : ℝ) - 1) * (b - a) := by ring
      _ = -(N : ℝ)⁻¹ * (b - a) := by rw [this]
      _ = -(((N : ℝ)⁻¹) * (b - a)) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNp.le)]
  calc
    (N : ℝ)⁻¹ * |b - a| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hNp.le)
    _ = 1 := inv_mul_cancel₀ hNp.ne'

end InterpHelpers

section ExtGraph

universe u

/-- Vertex set extending a model graph `V : Type u` with equivalence-class terminals `vc c`,
length-`R` legs `leg c k`, and bridge paths `bridge c₁ c₂ h k` whenever `w c₁ c₂ ≤ K'`. -/
inductive StrongBBFExtVertex (V : Type u) (C : Type u) (ord : C → ℕ)
    (w : C → C → ℕ) (K' R : ℕ) : Type u where
  | base : V → StrongBBFExtVertex V C ord w K' R
  | vc : C → StrongBBFExtVertex V C ord w K' R
  | leg : C → Fin (R - 1) → StrongBBFExtVertex V C ord w K' R
  | bridge : (c₁ c₂ : C) → (ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K') →
      Fin (w c₁ c₂ - 1) → StrongBBFExtVertex V C ord w K' R

/-- Retraction from `StrongBBFExtVertex V C ord w K' R` back to the base model `V`. -/
def StrongBBFExtVertex.proj {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (img : C → V) : StrongBBFExtVertex V C ord w K' R → V
  | .base v => v
  | .vc c => img c
  | .leg c _ => img c
  | .bridge c₁ _ _ _ => img c₁

@[simp, grind =] theorem StrongBBFExtVertex.proj_base {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} (img : C → V) (v : V) :
    (StrongBBFExtVertex.base v : StrongBBFExtVertex V C ord w K' R).proj img = v := rfl

@[simp, grind =] theorem StrongBBFExtVertex.proj_vc {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} (img : C → V) (c : C) :
    (StrongBBFExtVertex.vc c : StrongBBFExtVertex V C ord w K' R).proj img = img c := rfl

/-- Retraction `StrongBBFExtVertex.proj` sends every leg vertex `leg c k` to `img c`. -/
@[simp, grind =] theorem StrongBBFExtVertex.proj_leg {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} (img : C → V) (c : C) (k : Fin (R - 1)) :
    (StrongBBFExtVertex.leg c k : StrongBBFExtVertex V C ord w K' R).proj img = img c := rfl

/-- Retraction `StrongBBFExtVertex.proj` sends every bridge vertex `bridge c₁ c₂ h k` to
`img c₁`. -/
@[simp, grind =] theorem StrongBBFExtVertex.proj_bridge {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} (img : C → V) (c₁ c₂ : C)
    (h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K') (k : Fin (w c₁ c₂ - 1)) :
    (StrongBBFExtVertex.bridge c₁ c₂ h k : StrongBBFExtVertex V C ord w K' R).proj img =
      img c₁ := rfl

/-- Countability of `Metric.StrongBBFExtVertex V C ord w K' R` when `V` and `C` are countable. -/
theorem countable_strongBBFExtVertex {V C : Type u} [Countable V] [Countable C]
    {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ} :
    Countable (StrongBBFExtVertex V C ord w K' R) := by
  let enc : StrongBBFExtVertex V C ord w K' R → V ⊕ C ⊕ (C × ℕ) ⊕ (C × C × ℕ)
    | .base v => .inl v
    | .vc c => .inr (.inl c)
    | .leg c k => .inr (.inr (.inl (c, k.1)))
    | .bridge c₁ c₂ _ k => .inr (.inr (.inr (c₁, c₂, k.1)))
  refine Function.Injective.countable (f := enc) fun a b hab ↦ ?_
  cases a with
  | base v₁ => cases b with
    | base v₂ => simp only [enc, Sum.inl.injEq] at hab; rw [hab]
    | vc _ | leg _ _ | bridge _ _ _ _ => simp [enc] at hab
  | vc c₁ => cases b with
    | vc c₂ => simp only [enc, Sum.inr.injEq, Sum.inl.injEq] at hab; rw [hab]
    | base _ | leg _ _ | bridge _ _ _ _ => simp [enc] at hab
  | leg c₁ k₁ => cases b with
    | leg c₂ k₂ =>
      simp only [enc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, hk⟩
      exact congrArg (StrongBBFExtVertex.leg c₁) (Fin.ext hk)
    | base _ | vc _ | bridge _ _ _ _ => simp [enc] at hab
  | bridge c₁ c₂ h₁ k₁ => cases b with
    | bridge d₁ d₂ h₂ k₂ =>
      simp only [enc, Sum.inr.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl, hk⟩
      exact congrArg (StrongBBFExtVertex.bridge c₁ c₂ h₁) (Fin.ext hk)
    | base _ | vc _ | leg _ _ => simp [enc] at hab

end ExtGraph

end Metric

end

public section

namespace Metric

section ExtGraphBody

universe u

private def strongBBFExtRawAdj {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) :
    StrongBBFExtVertex V C ord w K' R → StrongBBFExtVertex V C ord w K' R → Prop
  | .base u, .base v => Γ.Adj u v
  | .base u, .leg c k => u = img c ∧ k.1 = 0
  | .leg c₁ k₁, .leg c₂ k₂ => c₁ = c₂ ∧ k₂.1 = k₁.1 + 1
  | .leg c₁ k, .vc c₂ => c₁ = c₂ ∧ k.1 + 2 = R
  | .vc c, .bridge c₁ _ _ k => c = c₁ ∧ k.1 = 0
  | .bridge a₁ a₂ _ k₁, .bridge b₁ b₂ _ k₂ => a₁ = b₁ ∧ a₂ = b₂ ∧ k₂.1 = k₁.1 + 1
  | .bridge c₁ c₂ _ k, .vc c => c = c₂ ∧ k.1 + 2 = w c₁ c₂
  | _, _ => False

private lemma strongBBFExtRawAdj_irrefl {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) (x : StrongBBFExtVertex V C ord w K' R) :
    ¬ strongBBFExtRawAdj Γ img x x := by
  cases x with
  | base v => exact Γ.loopless.irrefl v
  | vc c => exact id
  | leg c k => simp only [strongBBFExtRawAdj, not_and]; intro _; omega
  | bridge c₁ c₂ _ k => simp only [strongBBFExtRawAdj, not_and]; intro _ _; omega

/-- Graph structure on `Metric.StrongBBFExtVertex V C ord w K' R` attaching length-`R` legs
from `base (img c)` to `vc c` and length-`w c₁ c₂` bridges between `vc c₁` and `vc c₂`. -/
def strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) :
    SimpleGraph (StrongBBFExtVertex V C ord w K' R) where
  Adj a b := strongBBFExtRawAdj Γ img a b ∨ strongBBFExtRawAdj Γ img b a
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦
    h.elim (strongBBFExtRawAdj_irrefl Γ img a) (strongBBFExtRawAdj_irrefl Γ img a)⟩

/-- Adjacency characterization between base vertices in `Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_base_base {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {u v : V} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.base u) (.base v) ↔ Γ.Adj u v :=
  ⟨fun h ↦ h.elim id (fun h' ↦ Γ.symm.symm _ _ h'), fun h ↦ Or.inl h⟩

/-- Adjacency characterization between a base vertex and a leg vertex in
`Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_base_leg {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {u : V} {c : C}
    {k : Fin (R - 1)} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.base u) (.leg c k) ↔ u = img c ∧ k.1 = 0 :=
  ⟨fun h ↦ h.elim id False.elim, fun h ↦ Or.inl h⟩

/-- Adjacency characterization between two leg vertices in `Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_leg_leg {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {c₁ c₂ : C}
    {k₁ k₂ : Fin (R - 1)} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.leg c₁ k₁) (.leg c₂ k₂) ↔ c₁ = c₂ ∧ (k₂.1 = k₁.1 + 1 ∨ k₁.1 = k₂.1 + 1) := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr h⟩
  · rintro ⟨rfl, h | h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩

/-- Adjacency characterization between a leg vertex and a terminal vertex `vc` in
`Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_leg_vc {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {c₁ c₂ : C}
    {k : Fin (R - 1)} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.leg c₁ k) (.vc c₂) ↔ c₁ = c₂ ∧ k.1 + 2 = R :=
  ⟨fun h ↦ h.elim id False.elim, fun h ↦ Or.inl h⟩

/-- Adjacency characterization between a terminal vertex `vc` and a bridge vertex in
`Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_vc_bridge {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {c c₁ c₂ : C}
    {h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K'} {k : Fin (w c₁ c₂ - 1)} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.vc c) (.bridge c₁ c₂ h k) ↔
      (c = c₁ ∧ k.1 = 0) ∨ (c = c₂ ∧ k.1 + 2 = w c₁ c₂) :=
  Iff.rfl

/-- Adjacency characterization between two bridge vertices in `Metric.strongBBFExtGraph`. -/
@[simp, grind =] theorem strongBBFExtGraph_adj_bridge_bridge {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {a₁ a₂ b₁ b₂ : C}
    {h₁ : ord a₁ < ord a₂ ∧ w a₁ a₂ ≤ K'} {k₁ : Fin (w a₁ a₂ - 1)}
    {h₂ : ord b₁ < ord b₂ ∧ w b₁ b₂ ≤ K'} {k₂ : Fin (w b₁ b₂ - 1)} :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.bridge a₁ a₂ h₁ k₁) (.bridge b₁ b₂ h₂ k₂) ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ (k₂.1 = k₁.1 + 1 ∨ k₁.1 = k₂.1 + 1) := by
  constructor
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · exact ⟨rfl, rfl, Or.inl h⟩
    · exact ⟨rfl, rfl, Or.inr h⟩
  · rintro ⟨rfl, rfl, h | h⟩
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨rfl, rfl, h⟩

/-- No direct edges connect two terminal vertices `vc` in `Metric.strongBBFExtGraph`. -/
@[simp] theorem not_strongBBFExtGraph_adj_vc_vc {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} (c₁ c₂ : C) :
    ¬ (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.vc c₁) (.vc c₂) :=
  fun h ↦ h.elim False.elim False.elim

/-- No direct edges connect a base vertex to a terminal vertex `vc` in
`Metric.strongBBFExtGraph`. -/
@[simp] theorem not_strongBBFExtGraph_adj_base_vc {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} (u : V) (c : C) :
    ¬ (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.base u) (.vc c) :=
  fun h ↦ h.elim False.elim False.elim

/-- No direct edges connect a base vertex to a bridge vertex in `Metric.strongBBFExtGraph`. -/
@[simp] theorem not_strongBBFExtGraph_adj_base_bridge {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} (u : V) (c₁ c₂ : C)
    (h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K') (k : Fin (w c₁ c₂ - 1)) :
    ¬ (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.base u) (.bridge c₁ c₂ h k) :=
  fun hadj ↦ hadj.elim False.elim False.elim

/-- No direct edges connect a leg vertex to a bridge vertex in `Metric.strongBBFExtGraph`. -/
@[simp] theorem not_strongBBFExtGraph_adj_leg_bridge {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} (c : C) (k₁ : Fin (R - 1))
    (c₁ c₂ : C) (h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K') (k₂ : Fin (w c₁ c₂ - 1)) :
    ¬ (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.leg c k₁) (.bridge c₁ c₂ h k₂) :=
  fun hadj ↦ hadj.elim False.elim False.elim

private lemma strongBBFExtGraph_adj_base {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} {Γ : SimpleGraph V} {img : C → V} {u v : V} (h : Γ.Adj u v) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.base u) (.base v) :=
  Or.inl h

private def walkBaseLift {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} {img : C → V} {u v : V} :
    Γ.Walk u v → (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk
      (.base u) (.base v)
  | .nil => .nil
  | .cons h rest => .cons (strongBBFExtGraph_adj_base h) (walkBaseLift rest)

private lemma walkBaseLift_length {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} {img : C → V} {u v : V} (p : Γ.Walk u v) :
    (walkBaseLift (ord := ord) (w := w) (K' := K') (R := R) (img := img) p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkBaseLift, ih]

private lemma reachable_leg_to_base {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) (c : C) (k : Fin (R - 1)) :
    ∃ p : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk
        (.base (img c)) (.leg c k),
      p.length = k.1 + 1 := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
        (.base (img c)) (.leg c ⟨0, hm⟩) := Or.inl ⟨rfl, rfl⟩
    exact ⟨.cons hadj .nil, rfl⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
        (.leg c ⟨m, by omega⟩) (.leg c ⟨m + 1, hm⟩) := Or.inl ⟨rfl, rfl⟩
    refine ⟨p.concat hadj, ?_⟩
    simp [hp]

private lemma reachable_vc_to_base {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) (hR : 2 ≤ R) (c : C) :
    ∃ p : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk
        (.base (img c)) (.vc c),
      p.length = R := by
  obtain ⟨p, hp⟩ :=
    reachable_leg_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img c ⟨R - 2, by omega⟩
  have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.leg c ⟨R - 2, by omega⟩) (.vc c) :=
    Or.inl ⟨rfl, by dsimp; omega⟩
  refine ⟨p.concat hadj, ?_⟩
  simp [hp]; omega

private lemma reachable_bridge_to_vc_left {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    (Γ : SimpleGraph V) (img : C → V) (c₁ c₂ : C) (h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K')
    (k : Fin (w c₁ c₂ - 1)) :
    ∃ p : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk
        (.vc c₁) (.bridge c₁ c₂ h k),
      p.length = k.1 + 1 := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
        (.vc c₁) (.bridge c₁ c₂ h ⟨0, hm⟩) := Or.inl ⟨rfl, rfl⟩
    exact ⟨.cons hadj .nil, rfl⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
        (.bridge c₁ c₂ h ⟨m, by omega⟩) (.bridge c₁ c₂ h ⟨m + 1, hm⟩) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    refine ⟨p.concat hadj, ?_⟩
    simp [hp]

private lemma reachable_bridge_vc_left_to_right {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} (Γ : SimpleGraph V) (img : C → V) (hw : ∀ a b, 2 ≤ w a b)
    (c₁ c₂ : C) (h : ord c₁ < ord c₂ ∧ w c₁ c₂ ≤ K') :
    ∃ p : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk
        (.vc c₁) (.vc c₂),
      p.length = w c₁ c₂ := by
  have hw12 := hw c₁ c₂
  obtain ⟨p, hp⟩ :=
    reachable_bridge_to_vc_left (ord := ord) (w := w) (K' := K') (R := R)
      Γ img c₁ c₂ h ⟨w c₁ c₂ - 2, by omega⟩
  have hadj : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Adj
      (.bridge c₁ c₂ h ⟨w c₁ c₂ - 2, by omega⟩) (.vc c₂) :=
    Or.inl ⟨rfl, by dsimp; omega⟩
  refine ⟨p.concat hadj, ?_⟩
  simp [hp]; omega

/-- Connectivity of `Metric.strongBBFExtGraph Γ img` whenever `Γ.Connected` and `2 ≤ R`. -/
theorem connected_strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} (hconn : Γ.Connected) (img : C → V) (hR : 2 ≤ R) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Connected := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty (StrongBBFExtVertex V C ord w K' R) := ⟨.base v₀⟩
  have hreach : ∀ x : StrongBBFExtVertex V C ord w K' R,
      (strongBBFExtGraph Γ img).Reachable (.base v₀) x := fun x ↦ by
    cases x with
    | base v =>
      obtain ⟨p⟩ := hconn v₀ v
      exact ⟨walkBaseLift p⟩
    | vc c =>
      obtain ⟨p₁⟩ := hconn v₀ (img c)
      obtain ⟨p₂, _⟩ :=
        reachable_vc_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img hR c
      exact ⟨(walkBaseLift p₁).append p₂⟩
    | leg c k =>
      obtain ⟨p₁⟩ := hconn v₀ (img c)
      obtain ⟨p₂, _⟩ :=
        reachable_leg_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img c k
      exact ⟨(walkBaseLift p₁).append p₂⟩
    | bridge c₁ c₂ h k =>
      obtain ⟨p₁⟩ := hconn v₀ (img c₁)
      obtain ⟨p₂, _⟩ :=
        reachable_vc_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img hR c₁
      obtain ⟨p₃, _⟩ :=
        reachable_bridge_to_vc_left (ord := ord) (w := w) (K' := K') (R := R) Γ img c₁ c₂ h k
      exact ⟨((walkBaseLift p₁).append p₂).append p₃⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma abs_sub_le_walk_length {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} {img : C → V} {φ : StrongBBFExtVertex V C ord w K' R → ℝ}
    (hstep : ∀ a b, strongBBFExtRawAdj Γ img a b → |φ a - φ b| ≤ 1)
    {x y : StrongBBFExtVertex V C ord w K' R}
    (p : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Walk x y) :
    |φ x - φ y| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have h1 : |φ a - φ b| ≤ 1 :=
      hab.elim (hstep a b) (fun h ↦ abs_sub_comm (φ a) (φ b) ▸ hstep b a h)
    have htri := abs_sub_le (φ a) (φ b) (φ c)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma abs_sub_le_dist_ext {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} {img : C → V}
    (hconn' : (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).Connected)
    {φ : StrongBBFExtVertex V C ord w K' R → ℝ}
    (hstep : ∀ a b, strongBBFExtRawAdj Γ img a b → |φ a - φ b| ≤ 1)
    (x y : StrongBBFExtVertex V C ord w K' R) :
    |φ x - φ y| ≤ ((strongBBFExtGraph Γ img).dist x y : ℝ) := by
  obtain ⟨p, hp⟩ := hconn'.exists_isGeodesic x y
  rw [← hp]
  exact abs_sub_le_walk_length hstep p

private lemma abs_dist_sub_dist_le {V : Type u} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (u a b : V) :
    |(Γ.dist u a : ℝ) - (Γ.dist u b : ℝ)| ≤ (Γ.dist a b : ℝ) := by
  have t1 : (Γ.dist u a : ℝ) ≤ (Γ.dist u b : ℝ) + (Γ.dist b a : ℝ) := by
    exact_mod_cast hconn.dist_triangle
  have t2 : (Γ.dist u b : ℝ) ≤ (Γ.dist u a : ℝ) + (Γ.dist a b : ℝ) := by
    exact_mod_cast hconn.dist_triangle
  rw [SimpleGraph.dist_comm (u := b) (v := a)] at t1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Isometric preservation of `Γ.dist` on `base` vertices inside `Metric.strongBBFExtGraph`. -/
theorem dist_base_strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ} {K' R : ℕ}
    {Γ : SimpleGraph V} (hconn : Γ.Connected) (img : C → V) (hR : 2 ≤ R)
    (hw_bd : ∀ a b, (Γ.dist (img a) (img b) : ℝ) ≤ (w a b : ℝ))
    (u v : V) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
      (.base u) (.base v) = Γ.dist u v := by
  have hconn' := connected_strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R)
    hconn img hR
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hconn.exists_isGeodesic u v
    calc
      (strongBBFExtGraph Γ img).dist (.base u) (.base v) ≤ (walkBaseLift p).length :=
        SimpleGraph.dist_le (walkBaseLift p)
      _ = p.length := walkBaseLift_length p
      _ = Γ.dist u v := hp
  · let g : StrongBBFExtVertex V C ord w K' R → ℝ
      | .base x => (Γ.dist u x : ℝ)
      | .vc c => (Γ.dist u (img c) : ℝ)
      | .leg c _ => (Γ.dist u (img c) : ℝ)
      | .bridge c₁ c₂ _ k =>
          (Γ.dist u (img c₁) : ℝ) + ((k.1 + 1 : ℝ) / (w c₁ c₂ : ℝ)) *
            ((Γ.dist u (img c₂) : ℝ) - (Γ.dist u (img c₁) : ℝ))
    have hstep : ∀ a b, strongBBFExtRawAdj Γ img a b → |g a - g b| ≤ 1 := by
      intro a b hab
      cases a with
      | base x => cases b with
        | base y =>
          have hd1 : (Γ.dist x y : ℝ) = 1 := by
            exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj (G := Γ)).mpr hab
          simpa [g, hd1] using abs_dist_sub_dist_le hconn u x y
        | leg c k => simp only [strongBBFExtRawAdj] at hab; simp [g, hab.1]
        | vc _ | bridge _ _ _ _ => exact False.elim hab
      | vc c => cases b with
        | bridge c₁ c₂ h k =>
          simp only [strongBBFExtRawAdj] at hab
          rcases hab with ⟨rfl, hk0⟩
          have hw2 : 2 ≤ w c c₂ := by have := k.isLt; omega
          have hbd : (Γ.dist (img c₂) (img c) : ℝ) ≤ (w c c₂ : ℝ) := by
            rw [SimpleGraph.dist_comm (u := img c₂) (v := img c)]; exact hw_bd c c₂
          have htri := (abs_dist_sub_dist_le hconn u (img c₂) (img c)).trans hbd
          simpa [g, hk0] using abs_sub_interp_zero hw2 htri
        | base _ | vc _ | leg _ _ => exact False.elim hab
      | leg c₁ k₁ => cases b with
        | leg c₂ k₂ => simp only [strongBBFExtRawAdj] at hab; simp [g, hab.1]
        | vc c₂ => simp only [strongBBFExtRawAdj] at hab; simp [g, hab.1]
        | base _ | bridge _ _ _ _ => exact False.elim hab
      | bridge c₁ c₂ h k₁ => cases b with
        | bridge d₁ d₂ h' k₂ =>
          simp only [strongBBFExtRawAdj] at hab
          rcases hab with ⟨rfl, rfl, hk⟩
          have hw2 : 2 ≤ w c₁ c₂ := by have := k₁.isLt; omega
          have hbd : (Γ.dist (img c₂) (img c₁) : ℝ) ≤ (w c₁ c₂ : ℝ) := by
            rw [SimpleGraph.dist_comm (u := img c₂) (v := img c₁)]; exact hw_bd c₁ c₂
          have htri := (abs_dist_sub_dist_le hconn u (img c₂) (img c₁)).trans hbd
          exact abs_interp_step hw2 hk htri
        | vc c =>
          simp only [strongBBFExtRawAdj] at hab
          rcases hab with ⟨rfl, hk⟩
          have hw2 : 2 ≤ w c₁ c := by omega
          have hbd : (Γ.dist (img c) (img c₁) : ℝ) ≤ (w c₁ c : ℝ) := by
            rw [SimpleGraph.dist_comm (u := img c) (v := img c₁)]; exact hw_bd c₁ c
          have htri := (abs_dist_sub_dist_le hconn u (img c) (img c₁)).trans hbd
          exact abs_interp_end hw2 hk htri
        | base _ | leg _ _ => exact False.elim hab
    have hpot := abs_sub_le_dist_ext hconn' hstep (.base u) (.base v)
    simp only [g, SimpleGraph.dist_self, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at hpot
    exact_mod_cast hpot

/-- Upper bound `R` on the graph distance from any terminal `vc c` to its base anchor `img c`. -/
theorem dist_vc_base_le_strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} (Γ : SimpleGraph V) (img : C → V) (hR : 2 ≤ R) (c : C) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
      (.vc c) (.base (img c)) ≤ R := by
  obtain ⟨p, hp⟩ := reachable_vc_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img hR c
  rw [SimpleGraph.dist_comm]
  exact (SimpleGraph.dist_le p).trans_eq hp

/-- Upper bound `K' + R` on the graph distance from any vertex `x` to `.base (x.proj img)`. -/
theorem dist_proj_base_le_strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} (Γ : SimpleGraph V) (img : C → V) (hR : 2 ≤ R)
    (x : StrongBBFExtVertex V C ord w K' R) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
      x (.base (x.proj img)) ≤ K' + R := by
  cases x with
  | base v => simp
  | vc c => exact (dist_vc_base_le_strongBBFExtGraph Γ img hR c).trans (Nat.le_add_left R K')
  | leg c k =>
    obtain ⟨p, hp⟩ :=
      reachable_leg_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img c k
    rw [SimpleGraph.dist_comm]
    have hle := (SimpleGraph.dist_le p).trans_eq hp
    have hk : k.1 + 1 ≤ R := by have := k.isLt; omega
    exact hle.trans (hk.trans (Nat.le_add_left R K'))
  | bridge c₁ c₂ h k =>
    obtain ⟨p₁, hp₁⟩ :=
      reachable_bridge_to_vc_left (ord := ord) (w := w) (K' := K') (R := R) Γ img c₁ c₂ h k
    obtain ⟨p₂, hp₂⟩ :=
      reachable_vc_to_base (ord := ord) (w := w) (K' := K') (R := R) Γ img hR c₁
    rw [SimpleGraph.dist_comm]
    have hle := (SimpleGraph.dist_le (p₂.append p₁)).trans_eq (by
      rw [SimpleGraph.Walk.length_append, hp₂, hp₁])
    have hk : k.1 + 1 ≤ K' := by have := k.isLt; have := h.2; omega
    change (strongBBFExtGraph Γ img).dist (.base (img c₁)) (.bridge c₁ c₂ h k) ≤ K' + R
    exact hle.trans (by omega)

/-- The vertex retraction `StrongBBFExtVertex.proj img` is a `(2 * (K' + R))`-rough isometric
embedding from `(StrongBBFExtVertex V C ord w K' R, d_Γ')` into `(V, d_Γ)`. -/
theorem isRoughIsometricEmbedding_strongBBFExtVertex_proj {V C : Type u} {ord : C → ℕ}
    {w : C → C → ℕ} {K' R : ℕ} {Γ : SimpleGraph V} (hconn : Γ.Connected) (img : C → V)
    (hR : 2 ≤ R) (hw_bd : ∀ a b, (Γ.dist (img a) (img b) : ℝ) ≤ (w a b : ℝ)) :
    @Metric.IsRoughIsometricEmbedding (StrongBBFExtVertex V C ord w K' R) V
      (connected_strongBBFExtGraph hconn img hR).metricSpace.toPseudoMetricSpace
      hconn.metricSpace.toPseudoMetricSpace
      (2 * ((K' : ℝ) + (R : ℝ)))
      (StrongBBFExtVertex.proj img) := by
  let hconn' := connected_strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R)
    hconn img hR
  let _ : MetricSpace (StrongBBFExtVertex V C ord w K' R) := hconn'.metricSpace
  let _ : MetricSpace V := hconn.metricSpace
  rw [Metric.isRoughIsometricEmbedding_iff_abs]
  refine ⟨by positivity, fun x y ↦ ?_⟩
  have hbase : dist (x.proj img) (y.proj img) =
      dist (.base (x.proj img) : StrongBBFExtVertex V C ord w K' R) (.base (y.proj img)) := by
    rw [SimpleGraph.Connected.metricSpace_dist_eq, SimpleGraph.Connected.metricSpace_dist_eq,
      dist_base_strongBBFExtGraph hconn img hR hw_bd]
  have hx : dist x (.base (x.proj img)) ≤ (K' : ℝ) + (R : ℝ) := by
    rw [SimpleGraph.Connected.metricSpace_dist_eq]
    exact_mod_cast dist_proj_base_le_strongBBFExtGraph Γ img hR x
  have hy : dist y (.base (y.proj img)) ≤ (K' : ℝ) + (R : ℝ) := by
    rw [SimpleGraph.Connected.metricSpace_dist_eq]
    exact_mod_cast dist_proj_base_le_strongBBFExtGraph Γ img hR y
  have htri1 := dist_triangle4 (.base (x.proj img)) x y (.base (y.proj img))
  have htri2 := dist_triangle4 x (.base (x.proj img)) (.base (y.proj img)) y
  rw [dist_comm (.base (x.proj img)) x] at htri1
  rw [dist_comm (.base (y.proj img)) y] at htri2
  rw [hbase]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Upper bound `w c₁ c₂` on the extension-graph distance between distinct terminals `vc c₁` and
`vc c₂` whenever `w c₁ c₂ ≤ K'`. -/
theorem dist_vc_strongBBFExtGraph_le {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} (Γ : SimpleGraph V) (img : C → V) (hord : Function.Injective ord)
    (hw : ∀ a b, 2 ≤ w a b) (hw_symm : ∀ a b, w a b = w b a)
    {c₁ c₂ : C} (hne : c₁ ≠ c₂) (hle : w c₁ c₂ ≤ K') :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
      (.vc c₁) (.vc c₂) ≤ w c₁ c₂ := by
  rcases lt_trichotomy (ord c₁) (ord c₂) with hlt | heq | hgt
  · obtain ⟨p, hp⟩ :=
      reachable_bridge_vc_left_to_right (ord := ord) (w := w) (K' := K') (R := R)
        Γ img hw c₁ c₂ ⟨hlt, hle⟩
    exact (SimpleGraph.dist_le p).trans_eq hp
  · exact (hne (hord heq)).elim
  · obtain ⟨p, hp⟩ :=
      reachable_bridge_vc_left_to_right (ord := ord) (w := w) (K' := K') (R := R)
        Γ img hw c₂ c₁ ⟨hgt, (hw_symm c₁ c₂).symm ▸ hle⟩
    rw [SimpleGraph.dist_comm]
    exact (SimpleGraph.dist_le p).trans_eq (hp.trans (hw_symm c₂ c₁))

private lemma le_dist_vc_strongBBFExtGraph {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} {Γ : SimpleGraph V} (hconn : Γ.Connected) (img : C → V) (hR : 2 ≤ R)
    (hw_symm : ∀ a b, w a b = w b a) (hw_tri : ∀ a b c, w a c ≤ w a b + w b c)
    (hw_bd : ∀ a b, (Γ.dist (img a) (img b) : ℝ) ≤ (w a b : ℝ))
    {c₀ c : C} (hne : c₀ ≠ c) :
    min ((R : ℝ) + (Γ.dist (img c₀) (img c) : ℝ)) (w c₀ c : ℝ) ≤
      ((strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
        (.vc c₀) (.vc c) : ℝ) := by
  classical
  have hconn' := connected_strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R)
    hconn img hR
  let valVC : C → ℝ := fun x ↦
    if x = c₀ then 0 else min ((R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ)) (w c₀ x : ℝ)
  let h : StrongBBFExtVertex V C ord w K' R → ℝ
    | .base v => (R : ℝ) + (Γ.dist (img c₀) v : ℝ)
    | .vc x => valVC x
    | .leg x k =>
        let b := (R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ)
        b + ((k.1 + 1 : ℝ) / (R : ℝ)) * (valVC x - b)
    | .bridge c₁ c₂ _ k =>
        valVC c₁ + ((k.1 + 1 : ℝ) / (w c₁ c₂ : ℝ)) * (valVC c₂ - valVC c₁)
  have hval_diff : ∀ a b : C, |valVC b - valVC a| ≤ (w a b : ℝ) := by
    intro a b
    by_cases ha : a = c₀ <;> by_cases hb : b = c₀
    · simp [valVC, ha, hb]
    · simp only [valVC, ha, hb, ↓reduceIte, sub_zero]
      rw [abs_of_nonneg (le_min (by positivity) (Nat.cast_nonneg _))]
      exact min_le_right _ _
    · simp only [valVC, ha, hb, ↓reduceIte, zero_sub, abs_neg]
      rw [abs_of_nonneg (le_min (by positivity) (Nat.cast_nonneg _)), hw_symm a c₀]
      exact min_le_right _ _
    · simp only [valVC, ha, hb, ↓reduceIte]
      refine abs_min_sub_min_le ?_ ?_
      · have heq : ((R : ℝ) + (Γ.dist (img c₀) (img b) : ℝ)) -
            ((R : ℝ) + (Γ.dist (img c₀) (img a) : ℝ)) =
            (Γ.dist (img c₀) (img b) : ℝ) - (Γ.dist (img c₀) (img a) : ℝ) := by ring
        rw [heq]
        have hbd : (Γ.dist (img b) (img a) : ℝ) ≤ (w a b : ℝ) := by
          rw [SimpleGraph.dist_comm (u := img b) (v := img a)]; exact hw_bd a b
        exact (abs_dist_sub_dist_le hconn (img c₀) (img b) (img a)).trans hbd
      · have h1 : w c₀ b ≤ w c₀ a + w a b := hw_tri c₀ a b
        have h2 : w c₀ a ≤ w c₀ b + w b a := hw_tri c₀ b a
        rw [hw_symm b a] at h2
        have h1' : (w c₀ b : ℝ) ≤ (w c₀ a : ℝ) + (w a b : ℝ) := by exact_mod_cast h1
        have h2' : (w c₀ a : ℝ) ≤ (w c₀ b : ℝ) + (w a b : ℝ) := by exact_mod_cast h2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hleg_diff : ∀ x : C,
      |valVC x - ((R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ))| ≤ (R : ℝ) := by
    intro x
    by_cases hx : x = c₀
    · rw [hx]; simp [valVC, SimpleGraph.dist_self]
    · simp only [valVC, hx, ↓reduceIte]
      have hle : min ((R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ)) (w c₀ x : ℝ) ≤
          (R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ) := min_le_left _ _
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rcases le_total ((R : ℝ) + (Γ.dist (img c₀) (img x) : ℝ)) (w c₀ x : ℝ) with hlt | hle2
      · rw [min_eq_left hlt]; linarith
      · rw [min_eq_right hle2]
        linarith [hw_bd c₀ x]
  have hstep : ∀ a b, strongBBFExtRawAdj Γ img a b → |h a - h b| ≤ 1 := by
    intro a b hab
    cases a with
    | base x => cases b with
      | base y =>
        have hd1 : (Γ.dist x y : ℝ) = 1 := by
          exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj (G := Γ)).mpr hab
        have hdiff : h (.base x) - h (.base y) =
            (Γ.dist (img c₀) x : ℝ) - (Γ.dist (img c₀) y : ℝ) := by
          simp only [h]; ring
        rw [hdiff]
        simpa [hd1] using abs_dist_sub_dist_le hconn (img c₀) x y
      | leg c k =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, hk0⟩
        simpa [h, hk0] using abs_sub_interp_zero hR (hleg_diff c)
      | vc _ | bridge _ _ _ _ => exact False.elim hab
    | vc c => cases b with
      | bridge c₁ c₂ _ k =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, hk0⟩
        have hw2 : 2 ≤ w c c₂ := by have := k.isLt; omega
        simpa [h, hk0] using abs_sub_interp_zero hw2 (hval_diff c c₂)
      | base _ | vc _ | leg _ _ => exact False.elim hab
    | leg c₁ k₁ => cases b with
      | leg c₂ k₂ =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, hk⟩
        exact abs_interp_step hR hk (hleg_diff c₁)
      | vc c₂ =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, hk⟩
        exact abs_interp_end hR hk (hleg_diff c₁)
      | base _ | bridge _ _ _ _ => exact False.elim hab
    | bridge c₁ c₂ _ k₁ => cases b with
      | bridge d₁ d₂ _ k₂ =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, rfl, hk⟩
        have hw2 : 2 ≤ w c₁ c₂ := by have := k₁.isLt; omega
        exact abs_interp_step hw2 hk (hval_diff c₁ c₂)
      | vc c =>
        simp only [strongBBFExtRawAdj] at hab
        rcases hab with ⟨rfl, hk⟩
        have hw2 : 2 ≤ w c₁ c := by omega
        exact abs_interp_end hw2 hk (hval_diff c₁ c)
      | base _ | leg _ _ => exact False.elim hab
  have hpot := abs_sub_le_dist_ext hconn' hstep (.vc c₀) (.vc c)
  have hv0 : h (.vc c₀) = 0 := by simp [h, valVC]
  have hvc : h (.vc c) = min ((R : ℝ) + (Γ.dist (img c₀) (img c) : ℝ)) (w c₀ c : ℝ) := by
    simp [h, valVC, hne.symm]
  rw [hv0, hvc, zero_sub, abs_neg,
    abs_of_nonneg (le_min (by positivity) (Nat.cast_nonneg _))] at hpot
  exact hpot

/-- Exact threshold equivalence: `(strongBBFExtGraph Γ img).dist (.vc c₁) (.vc c₂) ≤ K'` if and
only if `w c₁ c₂ ≤ K'`. -/
theorem dist_vc_strongBBFExtGraph_le_iff {V C : Type u} {ord : C → ℕ} {w : C → C → ℕ}
    {K' R : ℕ} {Γ : SimpleGraph V} (hconn : Γ.Connected) (img : C → V)
    (hord : Function.Injective ord) (hRK : K' + 1 ≤ R)
    (hw : ∀ a b, 2 ≤ w a b) (hw_diag : ∀ a, w a a ≤ K') (hw_symm : ∀ a b, w a b = w b a)
    (hw_tri : ∀ a b c, w a c ≤ w a b + w b c)
    (hw_bd : ∀ a b, (Γ.dist (img a) (img b) : ℝ) ≤ (w a b : ℝ)) (c₁ c₂ : C) :
    (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
      (.vc c₁) (.vc c₂) ≤ K' ↔ w c₁ c₂ ≤ K' := by
  have hR : 2 ≤ R := by have := hw c₁ c₁; have := hw_diag c₁; omega
  by_cases heq : c₁ = c₂
  · subst heq; simp [hw_diag c₁]
  · constructor
    · intro hle
      by_contra hgt
      have hmin := le_dist_vc_strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R)
        hconn img hR hw_symm hw_tri hw_bd heq
      have hw_ge : ((K' + 1 : ℕ) : ℝ) ≤ (w c₁ c₂ : ℝ) := by
        exact_mod_cast (by omega : K' + 1 ≤ w c₁ c₂)
      have hR_ge : ((K' + 1 : ℕ) : ℝ) ≤ (R : ℝ) + (Γ.dist (img c₁) (img c₂) : ℝ) := by
        have h1 : ((K' + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRK
        linarith [show (0 : ℝ) ≤ (Γ.dist (img c₁) (img c₂) : ℝ) by positivity]
      have hdist_ge : ((K' + 1 : ℕ) : ℝ) ≤
          ((strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
            (.vc c₁) (.vc c₂) : ℝ) := (le_min hR_ge hw_ge).trans hmin
      have hdist_nat : K' + 1 ≤
          (strongBBFExtGraph (ord := ord) (w := w) (K' := K') (R := R) Γ img).dist
            (.vc c₁) (.vc c₂) := by
        exact_mod_cast hdist_ge
      omega
    · intro hle
      exact (dist_vc_strongBBFExtGraph_le Γ img hord hw hw_symm heq hle).trans hle

end ExtGraphBody

end Metric

end
