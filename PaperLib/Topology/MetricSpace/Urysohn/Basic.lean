module

public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith

/-!
# Finite Metric Extension Properties and the Rational Urysohn Space

This module formalizes Katětov's one-point metric extension predicate, Urysohn's finite metric and
rational metric extension properties, and the explicit inductive construction of the countable
rational Urysohn metric space $\mathbb{U}_0$ (`Metric.RationalUrysohn`).

## Main declarations

- `Metric.IsRationalMetric`: predicate asserting that all distances in a pseudometric space lie in
  the image of $\mathbb{Q}$ in $\mathbb{R}$.
- `Metric.IsOnePointMetricExt`: predicate asserting that a positive real-valued function on a
  metric space defines a valid one-point metric extension (a Katětov function).
- `Metric.HasFiniteMetricExtension`: Urysohn's finite metric extension property `(U)`, together
  with universe-polymorphic elimination `Metric.HasFiniteMetricExtension.exists_isometry_extend`.
- `Metric.HasFiniteRatMetricExtension`: the finite rational metric extension property, together
  with universe-polymorphic elimination `Metric.HasFiniteRatMetricExtension.exists_isometry_extend`.
- `Metric.hasFiniteMetricExtension_of_onePoint`,
  `Metric.hasFiniteRatMetricExtension_of_onePoint`: reduction of finite metric extensions to
  one-point Katětov extensions on finite subsets.
- `Metric.RationalUrysohn`: the countable rational Urysohn metric space $\mathbb{U}_0$ constructed
  on $\mathbb{N}$ by enumerating all finite rational Katětov extension tasks.
- `Metric.RationalUrysohn.isRationalMetric`,
  `Metric.RationalUrysohn.exists_onePoint_rat_ext`,
  `Metric.RationalUrysohn.hasFiniteRatMetricExtension`: rationality and finite rational extension
  properties of $\mathbb{U}_0$.

## Formalization notes

None.
-/

@[expose] public section

open Set

namespace Metric

section ExtensionDefs

/-- A pseudometric space `X` is **rational** (`Metric.IsRationalMetric X`) if every distance
`dist x y` belongs to the image of `ℚ` in `ℝ`. -/
def IsRationalMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ)

lemma isRationalMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsRationalMetric X = ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ) := rfl

@[simp, grind =]
lemma isRationalMetric_iff {X : Type*} [PseudoMetricSpace X] :
    IsRationalMetric X ↔ ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ) := Iff.rfl

/-- A function `f : A → ℝ` on a metric space `A` defines a **strict one-point metric extension**
(a positive Katětov function corresponding to a new point outside `A`) if `0 < f x` for all
`x : A` and `|f x - f y| ≤ dist x y ≤ f x + f y` for all `x, y : A`. -/
def IsOnePointMetricExt {A : Type*} [MetricSpace A] (f : A → ℝ) : Prop :=
  (∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y

lemma isOnePointMetricExt_def {A : Type*} [MetricSpace A] (f : A → ℝ) :
    IsOnePointMetricExt f =
      ((∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y) := rfl

@[simp, grind =]
lemma isOnePointMetricExt_iff {A : Type*} [MetricSpace A] {f : A → ℝ} :
    IsOnePointMetricExt f ↔
      (∀ x : A, 0 < f x) ∧ ∀ x y : A, |f x - f y| ≤ dist x y ∧ dist x y ≤ f x + f y := Iff.rfl

/-- A metric space `U` has the **finite metric extension property** (`HasFiniteMetricExtension U`,
Urysohn's property `(U)`) if for every finite metric space `X`, every subset `X₀ : Set X`, and
every isometric embedding `f : X₀ → U`, there exists an isometric embedding `g : X → U` extending
`f` on `X₀`. Quantifying `X` over `Type` avoids an auxiliary universe parameter; see
`HasFiniteMetricExtension.exists_isometry_extend` for finite metric spaces in arbitrary
universes. -/
def HasFiniteMetricExtension (U : Type*) [MetricSpace U] : Prop :=
  ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
    Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x

lemma hasFiniteMetricExtension_def (U : Type*) [MetricSpace U] :
    HasFiniteMetricExtension U =
      ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
        Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := rfl

@[simp, grind =]
lemma hasFiniteMetricExtension_iff {U : Type*} [MetricSpace U] :
    HasFiniteMetricExtension U ↔
      ∀ (X : Type) [MetricSpace X] [Finite X] (X₀ : Set X) (f : X₀ → U),
        Isometry f → ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := Iff.rfl

/-- A metric space `U₀` has the **finite rational metric extension property**
(`HasFiniteRatMetricExtension U₀`) if for every finite rational metric space `X`, every subset
`X₀ : Set X`, and every isometric embedding `f : X₀ → U₀`, there exists an isometric embedding
`g : X → U₀` extending `f` on `X₀`. See `HasFiniteRatMetricExtension.exists_isometry_extend` for
finite rational metric spaces in arbitrary universes. -/
def HasFiniteRatMetricExtension (U₀ : Type*) [MetricSpace U₀] : Prop :=
  ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
    ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f → ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x

lemma hasFiniteRatMetricExtension_def (U₀ : Type*) [MetricSpace U₀] :
    HasFiniteRatMetricExtension U₀ =
      ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
        ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f →
          ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := rfl

@[simp, grind =]
lemma hasFiniteRatMetricExtension_iff {U₀ : Type*} [MetricSpace U₀] :
    HasFiniteRatMetricExtension U₀ ↔
      ∀ (X : Type) [MetricSpace X] [Finite X], IsRationalMetric X →
        ∀ (X₀ : Set X) (f : X₀ → U₀), Isometry f →
          ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := Iff.rfl

/-- Small `Type 0` proxy copy of `Fin n` carrying the metric pulled back along `e : Fin n ≃ X`,
avoiding any topology or metric diamonds on `Fin n` itself. -/
private structure FinProxy {X : Type*} (n : ℕ) (e : Fin n ≃ X) : Type where
  idx : Fin n

private instance instFiniteFinProxy {X : Type*} (n : ℕ) (e : Fin n ≃ X) :
    Finite (FinProxy n e) :=
  Finite.of_injective (fun p ↦ p.idx) fun a b h ↦ by cases a; cases b; simp_all

private instance instMetricSpaceFinProxy {X : Type*} [MetricSpace X] (n : ℕ) (e : Fin n ≃ X) :
    MetricSpace (FinProxy n e) :=
  MetricSpace.induced (fun p ↦ e p.idx)
    (fun a b h ↦ by cases a; cases b; simpa using e.injective h) inferInstance

/-- Universe-polymorphic elimination for `HasFiniteMetricExtension`: if `U` satisfies `(U)`, then
every isometric embedding from a subset `X₀` of a finite metric space `X : Type*` in any universe
extends to an isometric embedding `X → U`. -/
theorem HasFiniteMetricExtension.exists_isometry_extend {U : Type*} [MetricSpace U]
    (hU : HasFiniteMetricExtension U) (X : Type*) [MetricSpace X] [Finite X]
    (X₀ : Set X) (f : X₀ → U) (hf : Isometry f) :
    ∃ g : X → U, Isometry g ∧ ∀ x : X₀, g x = f x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Y := FinProxy (Fintype.card X) e
  let Y₀ : Set Y := {y : Y | e y.idx ∈ X₀}
  let f₀ : Y₀ → U := fun y ↦ f ⟨e y.1.idx, y.2⟩
  have hf₀ : Isometry f₀ := by
    rw [isometry_iff_dist_eq]
    intro a b
    exact hf.dist_eq ⟨e a.1.idx, a.2⟩ ⟨e b.1.idx, b.2⟩
  obtain ⟨g₀, hg₀, hagree⟩ := hU Y Y₀ f₀ hf₀
  refine ⟨fun x ↦ g₀ ⟨e.symm x⟩, ?_, fun x ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro a b
    have hd := hg₀.dist_eq ⟨e.symm a⟩ ⟨e.symm b⟩
    change dist (g₀ ⟨e.symm a⟩) (g₀ ⟨e.symm b⟩) = dist (e (e.symm a)) (e (e.symm b)) at hd
    simpa [e.apply_symm_apply] using hd
  · have hx : e (e.symm x.1) ∈ X₀ := by simp [e.apply_symm_apply]
    have ha := hagree ⟨⟨e.symm x.1⟩, hx⟩
    dsimp only [f₀] at ha ⊢
    rw [ha]
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.1)

/-- Universe-polymorphic elimination for `HasFiniteRatMetricExtension`: if `U₀` satisfies the
finite rational metric extension property, then every isometric embedding from a subset `X₀` of a
finite rational metric space `X : Type*` in any universe extends to an isometric embedding
`X → U₀`. -/
theorem HasFiniteRatMetricExtension.exists_isometry_extend {U₀ : Type*} [MetricSpace U₀]
    (hU₀ : HasFiniteRatMetricExtension U₀) (X : Type*) [MetricSpace X] [Finite X]
    (hXrat : IsRationalMetric X) (X₀ : Set X) (f : X₀ → U₀) (hf : Isometry f) :
    ∃ g : X → U₀, Isometry g ∧ ∀ x : X₀, g x = f x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Y := FinProxy (Fintype.card X) e
  have hYrat : IsRationalMetric Y := fun a b ↦ hXrat (e a.idx) (e b.idx)
  let Y₀ : Set Y := {y : Y | e y.idx ∈ X₀}
  let f₀ : Y₀ → U₀ := fun y ↦ f ⟨e y.1.idx, y.2⟩
  have hf₀ : Isometry f₀ := by
    rw [isometry_iff_dist_eq]
    intro a b
    exact hf.dist_eq ⟨e a.1.idx, a.2⟩ ⟨e b.1.idx, b.2⟩
  obtain ⟨g₀, hg₀, hagree⟩ := hU₀ Y hYrat Y₀ f₀ hf₀
  refine ⟨fun x ↦ g₀ ⟨e.symm x⟩, ?_, fun x ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro a b
    have hd := hg₀.dist_eq ⟨e.symm a⟩ ⟨e.symm b⟩
    change dist (g₀ ⟨e.symm a⟩) (g₀ ⟨e.symm b⟩) = dist (e (e.symm a)) (e (e.symm b)) at hd
    simpa [e.apply_symm_apply] using hd
  · have hx : e (e.symm x.1) ∈ X₀ := by simp [e.apply_symm_apply]
    have ha := hagree ⟨⟨e.symm x.1⟩, hx⟩
    dsimp only [f₀] at ha ⊢
    rw [ha]
    congr 1
    exact Subtype.ext (e.apply_symm_apply x.1)

/-- The one-point metric extension property on finite subsets implies the full finite metric
extension property by induction on the number of points outside the initial subset. -/
theorem hasFiniteMetricExtension_of_onePoint {U : Type*} [MetricSpace U] [Nonempty U]
    (h1 : ∀ (A : Finset U) (f : A → ℝ), IsOnePointMetricExt f →
      ∃ z : U, ∀ a : A, dist z a = f a) :
    HasFiniteMetricExtension U := by
  classical
  intro X _ _ X₀ f hf
  have : Fintype X := Fintype.ofFinite X
  suffices h : ∀ (S : Finset X) (g : S → U), Isometry g →
      ∃ h' : X → U, Isometry h' ∧ ∀ x : S, h' x = g x by
    let S : Finset X := X₀.toFinset
    let e : S ≃ X₀ :=
      { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hg : Isometry (f ∘ e) := by
      rw [isometry_iff_dist_eq]
      intro a b
      exact hf.dist_eq (e a) (e b)
    obtain ⟨h', hh', hagree⟩ := h S (f ∘ e) hg
    exact ⟨h', hh', fun x ↦ hagree (e.symm x)⟩
  intro S
  induction hn : (Finset.univ \ S).card generalizing S with
  | zero =>
    intro g hg
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hn
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    refine ⟨fun x ↦ g ⟨x, hS ▸ Finset.mem_univ x⟩, ?_, fun _ ↦ rfl⟩
    rw [isometry_iff_dist_eq]
    intro a b
    exact hg.dist_eq ⟨a, _⟩ ⟨b, _⟩
  | succ k ih =>
    intro g hg
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    let A : Finset U := S.attach.image g
    have h_exists_z : ∃ z : U, ∀ x : S, dist z (g x) = dist b x.1 := by
      by_cases hS0 : S = ∅
      · obtain ⟨u₀⟩ := ‹Nonempty U›
        exact ⟨u₀, fun x ↦ absurd (hS0 ▸ x.2) (Finset.notMem_empty x.1)⟩
      · have hg_inj : Function.Injective g := hg.injective
        let invG : A → S := fun a ↦ (Finset.mem_image.mp a.2).choose
        have hinvG : ∀ a : A, g (invG a) = a.1 := fun a ↦
          (Finset.mem_image.mp a.2).choose_spec.2
        have hinvG_g : ∀ x : S,
            invG ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩ = x :=
          fun x ↦ hg_inj (hinvG _)
        let φ : A → ℝ := fun a ↦ dist b (invG a).1
        have hφ : IsOnePointMetricExt φ := by
          refine ⟨fun a ↦ dist_pos.mpr fun hEq ↦ hbS (hEq ▸ (invG a).2), fun a₁ a₂ ↦ ?_⟩
          have hd : dist a₁ a₂ = dist (invG a₁).1 (invG a₂).1 := by
            change dist (a₁ : U) (a₂ : U) = _
            calc dist (a₁ : U) (a₂ : U) = dist (g (invG a₁)) (g (invG a₂)) := by
                  rw [hinvG, hinvG]
              _ = dist (invG a₁) (invG a₂) := hg.dist_eq _ _
              _ = dist (invG a₁).1 (invG a₂).1 := rfl
          constructor
          · rw [hd]
            dsimp only [φ]
            rw [dist_comm b (invG a₁).1, dist_comm b (invG a₂).1]
            exact abs_dist_sub_le (invG a₁).1 (invG a₂).1 b
          · rw [hd]
            dsimp only [φ]
            rw [dist_comm b (invG a₁).1]
            exact dist_triangle (invG a₁).1 b (invG a₂).1
        obtain ⟨z, hz⟩ := h1 A φ hφ
        refine ⟨z, fun x ↦ ?_⟩
        let a : A := ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
        have hza := hz a
        simpa [a, φ, hinvG_g] using hza
    obtain ⟨z, hz⟩ := h_exists_z
    let S' : Finset X := insert b S
    let g' : S' → U := fun x ↦ if hx : x.1 ∈ S then g ⟨x.1, hx⟩ else z
    have hg' : Isometry g' := by
      rw [isometry_iff_dist_eq]
      intro x y
      by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S
      · simp only [g', hx, hy, ↓reduceDIte]
        exact hg.dist_eq ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · have hyb : y.1 = b := (Finset.mem_insert.mp y.2).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte]
        change dist (g ⟨x.1, hx⟩) z = dist x.1 y.1
        rw [dist_comm (g ⟨x.1, hx⟩) z, hz ⟨x.1, hx⟩, hyb, dist_comm b x.1]
      · have hxb : x.1 = b := (Finset.mem_insert.mp x.2).resolve_right hx
        simp only [g', hx, hy, ↓reduceDIte]
        change dist z (g ⟨y.1, hy⟩) = dist x.1 y.1
        rw [hz ⟨y.1, hy⟩, hxb]
      · have hxb : x.1 = b := (Finset.mem_insert.mp x.2).resolve_right hx
        have hyb : y.1 = b := (Finset.mem_insert.mp y.2).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte, dist_self]
        have hEq : x = y := Subtype.ext (hxb.trans hyb.symm)
        rw [hEq, dist_self]
    have hcard : (Finset.univ \ S').card = k := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase b := by
        ext x
        simp [S', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      rw [hsub, Finset.card_erase_of_mem hb, hn, Nat.add_sub_cancel]
    obtain ⟨h', hh', hagree'⟩ := ih S' hcard g' hg'
    refine ⟨h', hh', fun x ↦ ?_⟩
    have hx' : x.1 ∈ S' := Finset.mem_insert_of_mem x.2
    have h1' := hagree' ⟨x.1, hx'⟩
    simpa [g', x.2] using h1'

/-- The one-point rational metric extension property on finite subsets implies the full finite
rational metric extension property by induction on the number of added points. -/
theorem hasFiniteRatMetricExtension_of_onePoint {U₀ : Type*} [MetricSpace U₀] [Nonempty U₀]
    (h1 : ∀ (A : Finset U₀) (f : A → ℚ),
      IsOnePointMetricExt (fun a : A ↦ (f a : ℝ)) → ∃ z : U₀, ∀ a : A, dist z a = (f a : ℝ)) :
    HasFiniteRatMetricExtension U₀ := by
  classical
  intro X _ _ hXrat X₀ f hf
  have : Fintype X := Fintype.ofFinite X
  suffices h : ∀ (S : Finset X) (g : S → U₀), Isometry g →
      ∃ h' : X → U₀, Isometry h' ∧ ∀ x : S, h' x = g x by
    let S : Finset X := X₀.toFinset
    let e : S ≃ X₀ :=
      { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hg : Isometry (f ∘ e) := by
      rw [isometry_iff_dist_eq]
      intro a b
      exact hf.dist_eq (e a) (e b)
    obtain ⟨h', hh', hagree⟩ := h S (f ∘ e) hg
    exact ⟨h', hh', fun x ↦ hagree (e.symm x)⟩
  intro S
  induction hn : (Finset.univ \ S).card generalizing S with
  | zero =>
    intro g hg
    have hS : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hn
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    refine ⟨fun x ↦ g ⟨x, hS ▸ Finset.mem_univ x⟩, ?_, fun _ ↦ rfl⟩
    rw [isometry_iff_dist_eq]
    intro a b
    exact hg.dist_eq ⟨a, _⟩ ⟨b, _⟩
  | succ k ih =>
    intro g hg
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    let A : Finset U₀ := S.attach.image g
    have h_exists_z : ∃ z : U₀, ∀ x : S, dist z (g x) = dist b x.1 := by
      by_cases hS0 : S = ∅
      · obtain ⟨u₀⟩ := ‹Nonempty U₀›
        exact ⟨u₀, fun x ↦ absurd (hS0 ▸ x.2) (Finset.notMem_empty x.1)⟩
      · have hg_inj : Function.Injective g := hg.injective
        let invG : A → S := fun a ↦ (Finset.mem_image.mp a.2).choose
        have hinvG : ∀ a : A, g (invG a) = a.1 := fun a ↦
          (Finset.mem_image.mp a.2).choose_spec.2
        have hinvG_g : ∀ x : S,
            invG ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩ = x :=
          fun x ↦ hg_inj (hinvG _)
        let φq : A → ℚ := fun a ↦ (hXrat b (invG a).1).choose
        have hφq : ∀ a : A, (φq a : ℝ) = dist b (invG a).1 := fun a ↦
          (hXrat b (invG a).1).choose_spec.symm
        have hφ : IsOnePointMetricExt (fun a : A ↦ (φq a : ℝ)) := by
          refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
          · dsimp only
            rw [hφq]
            exact dist_pos.mpr fun hEq ↦ hbS (hEq ▸ (invG a).2)
          · dsimp only
            rw [hφq, hφq]
            have hd : dist a₁ a₂ = dist (invG a₁).1 (invG a₂).1 := by
              change dist (a₁ : U₀) (a₂ : U₀) = _
              calc dist (a₁ : U₀) (a₂ : U₀) = dist (g (invG a₁)) (g (invG a₂)) := by
                    rw [hinvG, hinvG]
                _ = dist (invG a₁) (invG a₂) := hg.dist_eq _ _
                _ = dist (invG a₁).1 (invG a₂).1 := rfl
            rw [hd]
            exact ⟨by rw [dist_comm b (invG a₁).1, dist_comm b (invG a₂).1]
                      exact abs_dist_sub_le (invG a₁).1 (invG a₂).1 b,
              by rw [dist_comm b (invG a₁).1]; exact dist_triangle (invG a₁).1 b (invG a₂).1⟩
        obtain ⟨z, hz⟩ := h1 A φq hφ
        refine ⟨z, fun x ↦ ?_⟩
        let a : A := ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
        have hza := hz a
        rw [hφq a, hinvG_g x] at hza
        exact hza
    obtain ⟨z, hz⟩ := h_exists_z
    let S' : Finset X := insert b S
    let g' : S' → U₀ := fun x ↦ if hx : x.1 ∈ S then g ⟨x.1, hx⟩ else z
    have hg' : Isometry g' := by
      rw [isometry_iff_dist_eq]
      intro x y
      by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S
      · simp only [g', hx, hy, ↓reduceDIte]
        exact hg.dist_eq ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · have hyb : y.1 = b := (Finset.mem_insert.mp y.2).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte]
        change dist (g ⟨x.1, hx⟩) z = dist x.1 y.1
        rw [dist_comm (g ⟨x.1, hx⟩) z, hz ⟨x.1, hx⟩, hyb, dist_comm b x.1]
      · have hxb : x.1 = b := (Finset.mem_insert.mp x.2).resolve_right hx
        simp only [g', hx, hy, ↓reduceDIte]
        change dist z (g ⟨y.1, hy⟩) = dist x.1 y.1
        rw [hz ⟨y.1, hy⟩, hxb]
      · have hxb : x.1 = b := (Finset.mem_insert.mp x.2).resolve_right hx
        have hyb : y.1 = b := (Finset.mem_insert.mp y.2).resolve_right hy
        simp only [g', hx, hy, ↓reduceDIte, dist_self]
        have hEq : x = y := Subtype.ext (hxb.trans hyb.symm)
        rw [hEq, dist_self]
    have hcard : (Finset.univ \ S').card = k := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase b := by
        ext x
        simp [S', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      rw [hsub, Finset.card_erase_of_mem hb, hn, Nat.add_sub_cancel]
    obtain ⟨h', hh', hagree'⟩ := ih S' hcard g' hg'
    refine ⟨h', hh', fun x ↦ ?_⟩
    have hx' : x.1 ∈ S' := Finset.mem_insert_of_mem x.2
    have h1' := hagree' ⟨x.1, hx'⟩
    simpa [g', x.2] using h1'

end ExtensionDefs

/-! ### Explicit Construction of the Rational Urysohn Space $\mathbb{U}_0$ -/

section RationalUrysohnConstruction

/-- A finite partial rational distance prescription on `{0, ..., n - 1}` is a list of pairs `(i, q)`
with `i : ℕ` and `q : ℚ`. Enumerating all such finite lists via `Encodable` along `Nat.unpair`
ensures that every finite list appears at arbitrarily large stages `m`. -/
private abbrev RatTask := List (ℕ × ℚ)

private noncomputable def taskAt (m : ℕ) : RatTask :=
  match Encodable.decode (α := RatTask) (Nat.unpair m).1 with
  | some t => t
  | none => []

private lemma exists_taskAt_gt (t : RatTask) (N : ℕ) :
    ∃ m > N, taskAt m = t := by
  let a := Encodable.encode t
  let m := Nat.pair a (N + 1)
  refine ⟨m, ?_, ?_⟩
  · have h2 : N + 1 ≤ m := Nat.right_le_pair a (N + 1)
    omega
  · simp [taskAt, m, a, Nat.unpair_pair]

/-- Validity of a task `t : RatTask` relative to a rational metric `d : Fin n → Fin n → ℚ`:
every `(i, q) ∈ t` has `i < n` and `q > 0`, and for all `(i, q₁), (j, q₂) ∈ t`,
`|q₁ - q₂| ≤ d i j ≤ q₁ + q₂`. -/
private def IsValidTask {n : ℕ} (d : Fin n → Fin n → ℚ) (t : RatTask) : Prop :=
  (∀ p ∈ t, ∃ _ : p.1 < n, 0 < p.2) ∧
  (∀ p₁ ∈ t, ∀ p₂ ∈ t, ∀ (h₁ : p₁.1 < n) (h₂ : p₂.1 < n),
    |p₁.2 - p₂.2| ≤ d ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ ∧ d ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ ≤ p₁.2 + p₂.2)

/-- A finite rational metric on `Fin n` stored as a symmetric zero-diagonal function satisfying the
triangle inequality. -/
private structure FinRatMetric (n : ℕ) where
  d : Fin n → Fin n → ℚ
  nonneg : ∀ i j, 0 ≤ d i j
  eq_zero : ∀ i j, d i j = 0 ↔ i = j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k

private lemma foldr_min_le_of_mem {α : Type*} [LinearOrder α] {l : List α} {a₀ x : α}
    (hx : x ∈ l) : l.foldr min a₀ ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

private lemma le_foldr_min_iff {α : Type*} [LinearOrder α] {l : List α} {a₀ c : α} :
    c ≤ l.foldr min a₀ ↔ c ≤ a₀ ∧ ∀ x ∈ l, c ≤ x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma foldr_min_mem_of_ne_nil {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    l.foldr min (l.head hl) ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons y ys =>
    have hmem : ∀ (zs : List α) (a : α), a ∈ y :: ys → (∀ z ∈ zs, z ∈ y :: ys) →
        zs.foldr min a ∈ y :: ys := by
      intro zs
      induction zs with
      | nil => intro a ha _; exact ha
      | cons z zs ih =>
        intro a ha hzs
        simp only [List.foldr_cons]
        rcases min_choice z (zs.foldr min a) with h | h <;> rw [h]
        · exact hzs z (List.mem_cons_self ..)
        · exact ih a ha (fun w hw ↦ hzs w (List.mem_cons_of_mem z hw))
    exact hmem (y :: ys) y (List.mem_cons_self ..) (fun _ h ↦ h)

/-- One-point rational Katětov extension adding vertex `n` to a `FinRatMetric n` via `t`. -/
private noncomputable def extendOnePoint {n : ℕ} (M : FinRatMetric n) (t : RatTask) :
    FinRatMetric (n + 1) := by
  classical
  let f : Fin n → ℚ := fun j ↦
    if hvalid : IsValidTask M.d t ∧ t ≠ [] then
      let vals : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ j
      vals.foldr min (vals.head (by simp [vals, hvalid.2]))
    else if hn : 0 < n then
      1 + Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun a ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b
    else 1
  have hf_pos : ∀ j : Fin n, 0 < f j := by
    intro j
    dsimp only [f]
    split_ifs with hvalid hn
    · set vals : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ j
      have hne : vals ≠ [] := by simp [vals, hvalid.2]
      have hmem := foldr_min_mem_of_ne_nil hne
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨p, hp⟩, _, heq⟩
      have hpos : 0 < p.2 := (hvalid.1.1 p hp).2
      have hnn : 0 ≤ M.d ⟨p.1, (hvalid.1.1 p hp).1⟩ j := M.nonneg _ _
      change 0 < vals.foldr min (vals.head hne)
      rw [← heq]
      linarith
    · have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) := by
        have h0 := Finset.le_sup' (f := fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b)
          (Finset.mem_univ ⟨0, hn⟩)
        have h1 := Finset.le_sup' (f := fun b ↦ M.d ⟨0, hn⟩ b) (Finset.mem_univ ⟨0, hn⟩)
        exact le_trans (M.nonneg _ _) (le_trans h1 h0)
      linarith
    · norm_num
  have hf_tri1 : ∀ i j : Fin n, f i ≤ f j + M.d j i := by
    intro i j
    dsimp only [f]
    split_ifs with hvalid hn
    · set valsj : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ j
      set valsi : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ i
      have hnej : valsj ≠ [] := by simp [valsj, hvalid.2]
      have hnei : valsi ≠ [] := by simp [valsi, hvalid.2]
      have hmem := foldr_min_mem_of_ne_nil hnej
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨p, hp⟩, _, heq⟩
      have hi_mem : p.2 + M.d ⟨p.1, (hvalid.1.1 p hp).1⟩ i ∈ valsi :=
        List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
      have hle := foldr_min_le_of_mem (a₀ := valsi.head hnei) hi_mem
      have htr := M.triangle ⟨p.1, (hvalid.1.1 p hp).1⟩ j i
      change valsi.foldr min (valsi.head hnei) ≤ valsj.foldr min (valsj.head hnej) + M.d j i
      rw [← heq]
      linarith
    · linarith [M.nonneg j i]
    · linarith [M.nonneg j i]
  have hf_tri2 : ∀ i j : Fin n, M.d i j ≤ f i + f j := by
    intro i j
    dsimp only [f]
    split_ifs with hvalid hn
    · set valsi : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ i
      set valsj : List ℚ := t.attach.map fun p ↦
        p.1.2 + M.d ⟨p.1.1, (hvalid.1.1 p.1 p.2).1⟩ j
      have hnei : valsi ≠ [] := by simp [valsi, hvalid.2]
      have hnej : valsj ≠ [] := by simp [valsj, hvalid.2]
      rcases List.mem_map.mp (foldr_min_mem_of_ne_nil hnei) with ⟨⟨p₁, hp₁⟩, _, heq₁⟩
      rcases List.mem_map.mp (foldr_min_mem_of_ne_nil hnej) with ⟨⟨p₂, hp₂⟩, _, heq₂⟩
      have h12 := (hvalid.1.2 p₁ hp₁ p₂ hp₂ (hvalid.1.1 p₁ hp₁).1 (hvalid.1.1 p₂ hp₂).1).2
      have ht1 := M.triangle i ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩ j
      have ht2 := M.triangle ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩ ⟨p₂.1, (hvalid.1.1 p₂ hp₂).1⟩ j
      have hsym := M.symm i ⟨p₁.1, (hvalid.1.1 p₁ hp₁).1⟩
      change M.d i j ≤ valsi.foldr min (valsi.head hnei) + valsj.foldr min (valsj.head hnej)
      rw [← heq₁, ← heq₂]
      linarith
    · have hle : M.d i j ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) := by
        have h0 := Finset.le_sup' (f := fun a ↦
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun b ↦ M.d a b) (Finset.mem_univ i)
        have h1 := Finset.le_sup' (f := fun b ↦ M.d i b) (Finset.mem_univ j)
        exact le_trans h1 h0
      have hnn := M.nonneg i j
      linarith
    · exact absurd i.2 (by omega)
  refine
    { d := fun i j ↦
        if hi : i.1 < n then
          if hj : j.1 < n then M.d ⟨i.1, hi⟩ ⟨j.1, hj⟩ else f ⟨i.1, hi⟩
        else
          if hj : j.1 < n then f ⟨j.1, hj⟩ else 0
      nonneg := ?_
      eq_zero := ?_
      symm := ?_
      triangle := ?_ }
  · intro i j
    split_ifs with hi hj hj
    · exact M.nonneg _ _
    · exact (hf_pos _).le
    · exact (hf_pos _).le
    · exact le_rfl
  · intro i j
    split_ifs with hi hj hj
    · rw [M.eq_zero]
      exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    · constructor
      · intro h; linarith [hf_pos ⟨i.1, hi⟩]
      · intro h; exact (hj (h ▸ hi)).elim
    · constructor
      · intro h; linarith [hf_pos ⟨j.1, hj⟩]
      · intro h; exact (hi (h.symm ▸ hj)).elim
    · simp only [true_iff]
      exact Fin.ext (by omega)
  · intro i j
    split_ifs with hi hj hj <;> try rfl
    exact M.symm _ _
  · intro i j k
    split_ifs with hi hk hj hj hk hj hj
    · exact M.triangle _ _ _
    · exact hf_tri2 _ _
    · have h1 := hf_tri1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
      rw [M.symm] at h1
      linarith
    · linarith
    · exact hf_tri1 _ _
    · linarith
    · linarith [hf_pos ⟨j.1, hj⟩]
    · linarith

private lemma extendOnePoint_old {n : ℕ} (M : FinRatMetric n) (t : RatTask)
    (i j : Fin n) :
    (extendOnePoint M t).d i.castSucc j.castSucc = M.d i j := by
  simp [extendOnePoint, i.2, j.2]

private lemma extendOnePoint_new_of_valid {n : ℕ} (M : FinRatMetric n) (t : RatTask)
    (hvalid : IsValidTask M.d t) (p : ℕ × ℚ) (hp : p ∈ t) :
    (extendOnePoint M t).d (Fin.last n) ⟨p.1, Nat.lt_succ_of_lt (hvalid.1 p hp).1⟩ = p.2 := by
  classical
  have hne : t ≠ [] := List.ne_nil_of_mem hp
  have hpi : p.1 < n := (hvalid.1 p hp).1
  have hv : IsValidTask M.d t ∧ t ≠ [] := ⟨hvalid, hne⟩
  have hlast : ¬ (Fin.last n : Fin (n + 1)).1 < n := by simp
  dsimp only [extendOnePoint]
  rw [dite_eq_right_of_eq_false (eq_false hlast), dite_eq_left_of_eq_true (eq_true hpi),
    dite_eq_left_of_eq_true (eq_true hv)]
  set vals : List ℚ := t.attach.map fun q ↦
    q.1.2 + M.d ⟨q.1.1, (hvalid.1 q.1 q.2).1⟩ ⟨p.1, hpi⟩
  have hvals_ne : vals ≠ [] := by simp [vals, hne]
  apply le_antisymm
  · have hmem : p.2 + M.d ⟨p.1, hpi⟩ ⟨p.1, hpi⟩ ∈ vals :=
      List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
    have hle := foldr_min_le_of_mem (a₀ := vals.head hvals_ne) hmem
    have hzero : M.d ⟨p.1, hpi⟩ ⟨p.1, hpi⟩ = 0 := (M.eq_zero _ _).mpr rfl
    linarith
  · rw [le_foldr_min_iff]
    have hall : ∀ x ∈ vals, p.2 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨q, hq⟩, _, rfl⟩
      have habs := (hvalid.2 p hp q hq hpi (hvalid.1 q hq).1).1
      rw [abs_le, M.symm] at habs
      linarith
    exact ⟨hall _ (List.head_mem hvals_ne), hall⟩

private noncomputable def urysohnStage : (n : ℕ) → FinRatMetric n
  | 0 =>
    { d := fun i _ ↦ Fin.elim0 i
      nonneg := fun i _ ↦ Fin.elim0 i
      eq_zero := fun i _ ↦ Fin.elim0 i
      symm := fun i _ ↦ Fin.elim0 i
      triangle := fun i _ _ ↦ Fin.elim0 i }
  | n + 1 => extendOnePoint (urysohnStage n) (taskAt n)

private lemma urysohnStage_eq_of_le {m n : ℕ} (hmn : m ≤ n) (i j : Fin m) :
    (urysohnStage n).d ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ =
      (urysohnStage m).d i j := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep := extendOnePoint_old (urysohnStage k) (taskAt k)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmk⟩
    exact hstep.trans ih

private noncomputable def urysohnRatDist (i j : ℕ) : ℚ :=
  let N := max i j + 1
  (urysohnStage N).d ⟨i, by omega⟩ ⟨j, by omega⟩

private lemma urysohnRatDist_eq_stage {N i j : ℕ} (hi : i < N) (hj : j < N) :
    urysohnRatDist i j = (urysohnStage N).d ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hle : max i j + 1 ≤ N := by omega
  exact (urysohnStage_eq_of_le hle ⟨i, by omega⟩ ⟨j, by omega⟩).symm

/-- The countable **rational Urysohn space** $\mathbb{U}_0$, constructed on `ℕ` with an explicit
rational metric obtained by iterating all finite rational Katětov one-point extensions. -/
structure RationalUrysohn : Type where
  /-- Underlying natural-number index of a point in the rational Urysohn space. -/
  idx : ℕ
  deriving DecidableEq

namespace RationalUrysohn

/-- Extensionality for points of `RationalUrysohn`. -/
@[ext]
lemma ext {x y : RationalUrysohn} (h : x.idx = y.idx) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Canonical bijection between `RationalUrysohn` and `ℕ`. -/
def equivNat : RationalUrysohn ≃ ℕ where
  toFun x := x.idx
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivNat_apply (x : RationalUrysohn) : equivNat x = x.idx := rfl

@[simp, grind =]
lemma equivNat_symm_apply (n : ℕ) : equivNat.symm n = ⟨n⟩ := rfl

/-- `RationalUrysohn` is countable. -/
instance instCountable : Countable RationalUrysohn :=
  Function.Injective.countable equivNat.injective

/-- `RationalUrysohn` is nonempty, witnessed by index `0`. -/
instance instNonempty : Nonempty RationalUrysohn := ⟨⟨0⟩⟩

/-- `RationalUrysohn` is infinite. -/
instance instInfinite : Infinite RationalUrysohn :=
  Infinite.of_surjective equivNat equivNat.surjective

end RationalUrysohn

end RationalUrysohnConstruction

end Metric

end

public section

namespace Metric.RationalUrysohn

/-- Explicit rational distance between two points of `RationalUrysohn`. -/
noncomputable def ratDist (x y : RationalUrysohn) : ℚ :=
  urysohnRatDist x.idx y.idx

private lemma ratDist_eq (x y : RationalUrysohn) : ratDist x y = urysohnRatDist x.idx y.idx := rfl

end Metric.RationalUrysohn

end

@[expose] public section

namespace Metric

section RationalUrysohnMetric

namespace RationalUrysohn

/-- Metric space structure on `RationalUrysohn` induced by `ratDist`. -/
noncomputable instance instMetricSpace : MetricSpace RationalUrysohn where
  dist x y := (ratDist x y : ℝ)
  dist_self x := by
    rw [ratDist_eq, urysohnRatDist_eq_stage (N := x.idx + 1) (by omega) (by omega),
      ((urysohnStage (x.idx + 1)).eq_zero _ _).mpr rfl]
    simp
  dist_comm x y := by
    congr 1
    rw [ratDist_eq, ratDist_eq,
      urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega)]
    exact (urysohnStage _).symm _ _
  dist_triangle x y z := by
    rw [ratDist_eq, ratDist_eq, ratDist_eq]
    exact_mod_cast (by
      let N := max (max x.idx y.idx) z.idx + 1
      rw [urysohnRatDist_eq_stage (N := N) (by omega) (by omega),
        urysohnRatDist_eq_stage (N := N) (by omega) (by omega),
        urysohnRatDist_eq_stage (N := N) (by omega) (by omega)]
      exact (urysohnStage N).triangle _ _ _)
  eq_of_dist_eq_zero {x y} h := by
    rw [ratDist_eq] at h
    have hq : urysohnRatDist x.idx y.idx = 0 := by exact_mod_cast h
    rw [urysohnRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      (urysohnStage _).eq_zero] at hq
    exact ext (congrArg Fin.val hq)

/-- Real distance in `RationalUrysohn` equals the coerced rational distance `ratDist`. -/
lemma dist_eq_ratDist (x y : RationalUrysohn) : dist x y = (ratDist x y : ℝ) := rfl

/-- All distances in `RationalUrysohn` are rational. -/
theorem isRationalMetric : IsRationalMetric RationalUrysohn :=
  fun x y ↦ ⟨ratDist x y, rfl⟩

/-- `RationalUrysohn` satisfies the one-point rational Katětov extension property. -/
theorem exists_onePoint_rat_ext (A : Finset RationalUrysohn) (f : A → ℚ)
    (hf : IsOnePointMetricExt (fun a : A ↦ (f a : ℝ))) :
    ∃ z : RationalUrysohn, ∀ a : A, dist z a = (f a : ℝ) := by
  classical
  let t : RatTask := A.attach.toList.map fun a ↦ (a.1.idx, f a)
  let N : ℕ := A.sup (fun x : RationalUrysohn ↦ x.idx) + 1
  obtain ⟨m, hmN, hmt⟩ := exists_taskAt_gt t N
  have hvalid : IsValidTask (urysohnStage m).d t := by
    constructor
    · intro p hp
      rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
      have haN : a.1.idx < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : RationalUrysohn ↦ x.idx) a.2)
      refine ⟨lt_trans haN hmN, ?_⟩
      have hpos : (0 : ℝ) < (f a : ℝ) := hf.1 a
      exact_mod_cast hpos
    · intro p₁ hp₁ p₂ hp₂ h₁ h₂
      rcases List.mem_map.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨a₂, _, rfl⟩
      have hd : ((urysohnStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) = dist a₁ a₂ := by
        change _ = dist a₁.1 a₂.1
        rw [dist_eq_ratDist, ratDist_eq, urysohnRatDist_eq_stage h₁ h₂]
      have h12 := hf.2 a₁ a₂
      constructor
      · exact_mod_cast (show |(f a₁ : ℝ) - (f a₂ : ℝ)| ≤
            ((urysohnStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) by rw [hd]; exact h12.1)
      · exact_mod_cast (show ((urysohnStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) ≤
            (f a₁ : ℝ) + (f a₂ : ℝ) by rw [hd]; exact h12.2)
  refine ⟨⟨m⟩, fun a ↦ ?_⟩
  have hpa : (a.1.idx, f a) ∈ t :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  have haN : a.1.idx < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun x : RationalUrysohn ↦ x.idx) a.2)
  have ham : a.1.idx < m := lt_trans haN hmN
  rw [dist_eq_ratDist, ratDist_eq,
    urysohnRatDist_eq_stage (N := m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_of_lt ham)]
  change ((extendOnePoint (urysohnStage m) (taskAt m)).d (Fin.last m)
    ⟨a.1.idx, Nat.lt_succ_of_lt ham⟩ : ℝ) = (f a : ℝ)
  rw [hmt]
  exact_mod_cast extendOnePoint_new_of_valid (urysohnStage m) t hvalid (a.1.idx, f a) hpa

/-- `RationalUrysohn` satisfies the finite rational metric extension property. -/
theorem hasFiniteRatMetricExtension : HasFiniteRatMetricExtension RationalUrysohn :=
  hasFiniteRatMetricExtension_of_onePoint exists_onePoint_rat_ext

end RationalUrysohn

end RationalUrysohnMetric

end Metric
