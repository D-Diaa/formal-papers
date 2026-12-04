module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Topology.Digital.Homotopy
import Mathlib.Tactic.IntervalCases

/-!
# Digital Fibrations, Schwarz Genus, LS-Category, and Digital Topological Complexity

Reusable foundations for Karaca–Vergili digital fiber bundles, Ege–Karaca digital fibrations
and fibrational substitutes, digital fiber homotopy equivalence, unnormalized digital Schwarz
genus, digital Lusternik–Schnirelmann category, and Karaca–Is digital topological complexity
$\mathrm{TC}(Y, \kappa)$ on `SimpleGraph` carriers.

## Main declarations

- **Bundles, fibrations & fiber homotopy**: `IsDigitalFiberBundle`, `IsBoxerFibration`,
  `isBoxerFibration_id`, `IsBoxerFibration.comp`, `isBoxerFibration_fst`,
  `isBoxerFibration_snd`, `IsDigitalFibrationalSubstitute`, `IsDigitalFiberHomotopy`,
  `DigitallyFiberHomotopic`, `IsDigitalFiberHomotopyEquiv`, `DigitallyFiberHomotopyEquivalent`.
- **Genus, LS-category & topological complexity**: `HasLocalSectionCover`,
  `digitalSchwarzGenus`, `digitalMapSchwarzGenus`,
  `digitalSchwarzGenus_eq_of_digitallyFiberHomotopyEquivalent`,
  `digitalMapSchwarzGenus_eq_of_isBoxerFibration`, `HasContractibleCover`, `digitalCat`,
  `HasMapContractibleCover`, `digitalMapCat`, `digitalMapCat_id`, `pathEndpointEval`,
  `isDigitallyContinuous_pathEndpointEval`, `digitalTCAt`, `digitalTC`, `digitalTCAt_anti`,
  `digitalTC_eq_sInf_variable_step`.
- **Structural theorems & digital circle benchmarks**: `digitalSchwarzGenus_le_digitalCat`,
  `digitalSchwarzGenus_eq_digitalCat_of_contractible`, `digitalCat_eq_one_iff`,
  `digitalCat_le_digitalTC`, `digitalTC_eq_one_of_contractible`, `digitalTC_eq_one_iff`,
  `digitalCat_le_of_domination`, `digitalTC_le_of_domination`, `digitalCat_eq_of_homotopyEquiv`,
  `digitalTC_eq_of_homotopyEquiv`, `isDigitallyContractible_digitalSphereGraph_one_c8`,
  `digitalTC_digitalSphereGraph_one_c8`, `not_isDigitallyContractible_digitalSphereGraph_one_c4`,
  `digitalTC_digitalSphereGraph_one_c4`.
-/

@[expose] public section

namespace DigitalTopology

open SimpleGraph SimpleGraph.Digital PaperLib.SimpleGraph PaperLib.SimpleGraph.Digital

open scoped SimpleGraph

/-! ### 1. Digital Fiber Bundles, Digital Fibrations, and Fiber Homotopy -/

section FibrationsAndFiberHomotopy

universe u v w u₁ u₂

variable {Y : Type u} {Z : Type v} {T : Type u₁} {W : Type u₂}
  {κ : SimpleGraph Y} {μ : SimpleGraph Z} {τ : SimpleGraph T} {ν : SimpleGraph W}

/-- Karaca–Vergili digital fiber bundle predicate for `g : Y → Z` with model fiber `(T, τ)`. -/
def IsDigitalFiberBundle (κ : SimpleGraph Y) (μ : SimpleGraph Z) (τ : SimpleGraph T)
    (g : Y → Z) : Prop :=
  Connected μ ∧ Function.Surjective g ∧
    (∀ z : Z, Nonempty (DigitalIso (κ.induce (g ⁻¹' {z})) τ)) ∧
    (∀ z : Z, ∃ V : Set Z, z ∈ V ∧ Connected (μ.induce V) ∧
      ∃ φ : DigitalIso (κ.induce (g ⁻¹' V)) (μ.induce V ⊠ τ),
        ∀ y : g ⁻¹' V, (φ y).1.1 = g y.1)

theorem isDigitalFiberBundle_def (κ : SimpleGraph Y) (μ : SimpleGraph Z) (τ : SimpleGraph T)
    (g : Y → Z) : IsDigitalFiberBundle κ μ τ g =
      (Connected μ ∧ Function.Surjective g ∧
        (∀ z : Z, Nonempty (DigitalIso (κ.induce (g ⁻¹' {z})) τ)) ∧
        (∀ z : Z, ∃ V : Set Z, z ∈ V ∧ Connected (μ.induce V) ∧
          ∃ φ : DigitalIso (κ.induce (g ⁻¹' V)) (μ.induce V ⊠ τ),
            ∀ y : g ⁻¹' V, (φ y).1.1 = g y.1)) := rfl

@[simp, grind =] theorem isDigitalFiberBundle_iff {g : Y → Z} :
    IsDigitalFiberBundle κ μ τ g ↔
      Connected μ ∧ Function.Surjective g ∧
      (∀ z : Z, Nonempty (DigitalIso (κ.induce (g ⁻¹' {z})) τ)) ∧
      (∀ z : Z, ∃ V : Set Z, z ∈ V ∧ Connected (μ.induce V) ∧
        ∃ φ : DigitalIso (κ.induce (g ⁻¹' V)) (μ.induce V ⊠ τ),
          ∀ y : g ⁻¹' V, (φ y).1.1 = g y.1) := Iff.rfl

/-- Ege–Karaca digital fibration predicate via separate-variable Boxer homotopy lifting. -/
def IsBoxerFibration (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) : Prop :=
  DigitalContinuous κ μ g ∧
    ∀ {X : Type w} (ρ : SimpleGraph X) (f : X → Y) (m : ℕ)
      (H : X × Set.Icc (0 : ℤ) m → Z),
      DigitalContinuous ρ κ f →
      DigitalContinuous (ρ □ digitalIntervalGraph 0 m) μ H →
      (∀ x, H (x, digitalIntervalZero m) = g (f x)) →
      ∃ Htilde : X × Set.Icc (0 : ℤ) m → Y,
        DigitalContinuous (ρ □ digitalIntervalGraph 0 m) κ Htilde ∧
        (∀ x, Htilde (x, digitalIntervalZero m) = f x) ∧
        (∀ x t, g (Htilde (x, t)) = H (x, t))

theorem isBoxerFibration_def (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) :
    IsBoxerFibration.{u, v, w} κ μ g =
      (DigitalContinuous κ μ g ∧
        ∀ {X : Type w} (ρ : SimpleGraph X) (f : X → Y) (m : ℕ)
          (H : X × Set.Icc (0 : ℤ) m → Z),
          DigitalContinuous ρ κ f →
          DigitalContinuous (ρ □ digitalIntervalGraph 0 m) μ H →
          (∀ x, H (x, digitalIntervalZero m) = g (f x)) →
          ∃ Htilde : X × Set.Icc (0 : ℤ) m → Y,
            DigitalContinuous (ρ □ digitalIntervalGraph 0 m) κ Htilde ∧
            (∀ x, Htilde (x, digitalIntervalZero m) = f x) ∧
            (∀ x t, g (Htilde (x, t)) = H (x, t))) := rfl

@[simp, grind =] theorem isBoxerFibration_iff {g : Y → Z} :
    IsBoxerFibration.{u, v, w} κ μ g ↔
      DigitalContinuous κ μ g ∧
      ∀ {X : Type w} (ρ : SimpleGraph X) (f : X → Y) (m : ℕ)
        (H : X × Set.Icc (0 : ℤ) m → Z),
        DigitalContinuous ρ κ f →
        DigitalContinuous (ρ □ digitalIntervalGraph 0 m) μ H →
        (∀ x, H (x, digitalIntervalZero m) = g (f x)) →
        ∃ Htilde : X × Set.Icc (0 : ℤ) m → Y,
          DigitalContinuous (ρ □ digitalIntervalGraph 0 m) κ Htilde ∧
          (∀ x, Htilde (x, digitalIntervalZero m) = f x) ∧
          (∀ x t, g (Htilde (x, t)) = H (x, t)) := Iff.rfl

/-- Homotopy lifting projection for a digital fibration on `X : Type w`. -/
theorem IsBoxerFibration.lift {g : Y → Z} (hg : IsBoxerFibration.{u, v, w} κ μ g)
    {X : Type w} {ρ : SimpleGraph X} {f : X → Y} {m : ℕ} {H : X × Set.Icc (0 : ℤ) m → Z}
    (hf : DigitalContinuous ρ κ f)
    (hH : DigitalContinuous (ρ □ digitalIntervalGraph 0 m) μ H)
    (h0 : ∀ x, H (x, digitalIntervalZero m) = g (f x)) :
    ∃ Htilde : X × Set.Icc (0 : ℤ) m → Y,
      DigitalContinuous (ρ □ digitalIntervalGraph 0 m) κ Htilde ∧
      (∀ x, Htilde (x, digitalIntervalZero m) = f x) ∧
      (∀ x t, g (Htilde (x, t)) = H (x, t)) :=
  hg.2 ρ f m H hf hH h0

/-- The identity map on `(Y, κ)` is a digital fibration. -/
theorem isBoxerFibration_id (κ : SimpleGraph Y) : IsBoxerFibration.{u, u, w} κ κ id :=
  ⟨digitalContinuous_id κ, fun _ _ _ H _ hH h0 ↦ ⟨H, hH, h0, fun _ _ ↦ rfl⟩⟩

/-- Composition of two digital fibrations is a digital fibration. -/
theorem IsBoxerFibration.comp {Y₁ Y₂ Y₃ : Type*} {κ₁ : SimpleGraph Y₁}
    {κ₂ : SimpleGraph Y₂} {κ₃ : SimpleGraph Y₃} {g : Y₂ → Y₃} {f : Y₁ → Y₂}
    (hg : IsBoxerFibration.{_, _, w} κ₂ κ₃ g) (hf : IsBoxerFibration.{_, _, w} κ₁ κ₂ f) :
    IsBoxerFibration.{_, _, w} κ₁ κ₃ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun ρ φ m H hφ hH h0 ↦ ?_⟩
  obtain ⟨H₁, hH₁, hH₁0, hH₁g⟩ := hg.lift (hf.1.comp hφ) hH h0
  obtain ⟨H₂, hH₂, hH₂0, hH₂f⟩ := hf.lift hφ hH₁ hH₁0
  exact ⟨H₂, hH₂, hH₂0, fun x t ↦ by rw [Function.comp_apply, hH₂f, hH₁g]⟩

/-- First projection `Prod.fst : (Y × Z, κ ⊠ μ) → (Y, κ)` is a digital fibration. -/
theorem isBoxerFibration_fst (κ : SimpleGraph Y) (μ : SimpleGraph Z) :
    IsBoxerFibration.{max u v, u, w} (κ ⊠ μ) κ Prod.fst := by
  refine ⟨digitalContinuous_fst κ μ, fun ρ f m H hf hH h0 ↦ ?_⟩
  refine ⟨fun p ↦ (H p, (f p.1).2), ?_, fun x ↦ Prod.ext (h0 x) rfl, fun _ _ ↦ rfl⟩
  rw [digitalContinuous_boxProd_iff] at hH ⊢
  exact ⟨fun t ↦ (hH.1 t).prodMk ((digitalContinuous_snd κ μ).comp hf),
    fun x ↦ (hH.2 x).prodMk (digitalContinuous_const (digitalIntervalGraph 0 m) μ (f x).2)⟩

/-- Second projection `Prod.snd : (Y × Z, κ ⊠ μ) → (Z, μ)` is a digital fibration. -/
theorem isBoxerFibration_snd (κ : SimpleGraph Y) (μ : SimpleGraph Z) :
    IsBoxerFibration.{max u v, v, w} (κ ⊠ μ) μ Prod.snd := by
  refine ⟨digitalContinuous_snd κ μ, fun ρ f m H hf hH h0 ↦ ?_⟩
  refine ⟨fun p ↦ ((f p.1).1, H p), ?_, fun x ↦ Prod.ext rfl (h0 x), fun _ _ ↦ rfl⟩
  rw [digitalContinuous_boxProd_iff] at hH ⊢
  exact ⟨fun t ↦ ((digitalContinuous_fst κ μ).comp hf).prodMk (hH.1 t),
    fun x ↦ (digitalContinuous_const (digitalIntervalGraph 0 m) κ (f x).1).prodMk (hH.2 x)⟩

/-- Digital fibrational substitute `(T, τ, k, ghat)` of `g : Y → Z`. -/
def IsDigitalFibrationalSubstitute {Y : Type u} {Z : Type v} {T : Type u₁}
    (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z)
    (τ : SimpleGraph T) (k : Y → T) (ghat : T → Z) : Prop :=
  IsBoxerFibration.{u₁, v, w} τ μ ghat ∧ IsBoxerHomotopyEquivMap κ τ k ∧ ghat ∘ k = g

theorem isDigitalFibrationalSubstitute_def {Y : Type u} {Z : Type v} {T : Type u₁}
    (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z)
    (τ : SimpleGraph T) (k : Y → T) (ghat : T → Z) :
    IsDigitalFibrationalSubstitute.{u, v, w, u₁} κ μ g τ k ghat =
      (IsBoxerFibration.{u₁, v, w} τ μ ghat ∧ IsBoxerHomotopyEquivMap κ τ k ∧ ghat ∘ k = g) := rfl

@[simp, grind =] theorem isDigitalFibrationalSubstitute_iff
    {Y : Type u} {Z : Type v} {T : Type u₁} {κ : SimpleGraph Y} {μ : SimpleGraph Z}
    {τ : SimpleGraph T} {g : Y → Z} {k : Y → T} {ghat : T → Z} :
    IsDigitalFibrationalSubstitute.{u, v, w, u₁} κ μ g τ k ghat ↔
      IsBoxerFibration.{u₁, v, w} τ μ ghat ∧
        IsBoxerHomotopyEquivMap κ τ k ∧ ghat ∘ k = g := Iff.rfl

/-- `m`-step digital fiber homotopy over `g : Y → Z` between maps `h₀, h₁ : T → Y`. -/
def IsDigitalFiberHomotopy (κ : SimpleGraph Y) (τ : SimpleGraph T)
    (g : Y → Z) (m : ℕ) (h₀ h₁ : T → Y) (G : T × Set.Icc (0 : ℤ) m → Y) : Prop :=
  IsBoxerHomotopy τ κ m h₀ h₁ G ∧ ∀ x t, g (G (x, t)) = g (h₀ x)

theorem isDigitalFiberHomotopy_def (κ : SimpleGraph Y) (τ : SimpleGraph T)
    (g : Y → Z) (m : ℕ) (h₀ h₁ : T → Y) (G : T × Set.Icc (0 : ℤ) m → Y) :
    IsDigitalFiberHomotopy κ τ g m h₀ h₁ G =
      (IsBoxerHomotopy τ κ m h₀ h₁ G ∧ ∀ x t, g (G (x, t)) = g (h₀ x)) := rfl

@[simp, grind =] theorem isDigitalFiberHomotopy_iff {g : Y → Z} {m : ℕ} {h₀ h₁ : T → Y}
    {G : T × Set.Icc (0 : ℤ) m → Y} : IsDigitalFiberHomotopy κ τ g m h₀ h₁ G ↔
      IsBoxerHomotopy τ κ m h₀ h₁ G ∧ ∀ x t, g (G (x, t)) = g (h₀ x) := Iff.rfl

/-- Digital fiber homotopy relation over `g : Y → Z`. -/
def DigitallyFiberHomotopic (κ : SimpleGraph Y) (τ : SimpleGraph T)
    (g : Y → Z) (h₀ h₁ : T → Y) : Prop :=
  DigitalContinuous τ κ h₀ ∧ DigitalContinuous τ κ h₁ ∧ g ∘ h₀ = g ∘ h₁ ∧
    ∃ m : ℕ, ∃ G : T × Set.Icc (0 : ℤ) m → Y, IsDigitalFiberHomotopy κ τ g m h₀ h₁ G

theorem digitallyFiberHomotopic_def (κ : SimpleGraph Y) (τ : SimpleGraph T)
    (g : Y → Z) (h₀ h₁ : T → Y) : DigitallyFiberHomotopic κ τ g h₀ h₁ =
      (DigitalContinuous τ κ h₀ ∧ DigitalContinuous τ κ h₁ ∧ g ∘ h₀ = g ∘ h₁ ∧
        ∃ m : ℕ, ∃ G : T × Set.Icc (0 : ℤ) m → Y, IsDigitalFiberHomotopy κ τ g m h₀ h₁ G) := rfl

@[simp, grind =] theorem digitallyFiberHomotopic_iff {g : Y → Z} {h₀ h₁ : T → Y} :
    DigitallyFiberHomotopic κ τ g h₀ h₁ ↔
      DigitalContinuous τ κ h₀ ∧ DigitalContinuous τ κ h₁ ∧ g ∘ h₀ = g ∘ h₁ ∧
      ∃ m : ℕ, ∃ G : T × Set.Icc (0 : ℤ) m → Y, IsDigitalFiberHomotopy κ τ g m h₀ h₁ G :=
  Iff.rfl

/-- Reflexivity of `DigitallyFiberHomotopic`. -/
theorem DigitallyFiberHomotopic.refl {g : Y → Z} {h : T → Y} (hh : DigitalContinuous τ κ h) :
    DigitallyFiberHomotopic κ τ g h h :=
  ⟨hh, hh, rfl, 0, fun p ↦ h p.1,
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ hh, fun x ↦ digitalContinuous_const _ _ (h x)⟩,
    fun _ _ ↦ rfl⟩

/-- Symmetry of `DigitallyFiberHomotopic`. -/
theorem DigitallyFiberHomotopic.symm {g : Y → Z} {h₀ h₁ : T → Y}
    (H : DigitallyFiberHomotopic κ τ g h₀ h₁) : DigitallyFiberHomotopic κ τ g h₁ h₀ := by
  rcases H with ⟨hh₀, hh₁, hproj, m, G, ⟨hG0, hGm, hGt, hGx⟩, hfib⟩
  refine ⟨hh₁, hh₀, hproj.symm, m, fun p ↦ G (p.1, reverseInterval m p.2),
    ⟨fun x ↦ by simp [hGm], fun x ↦ by simp [hG0], fun t ↦ hGt (reverseInterval m t),
      fun x ↦ (hGx x).comp
        (Iso.digitalContinuous (reverseIntervalIso m))⟩, fun x t ↦ ?_⟩
  rw [hfib, ← Function.comp_apply (f := g) (g := h₀), hproj, Function.comp_apply]

/-- Transitivity of `DigitallyFiberHomotopic`. -/
theorem DigitallyFiberHomotopic.trans {g : Y → Z} {h₀ h₁ h₂ : T → Y}
    (H₁ : DigitallyFiberHomotopic κ τ g h₀ h₁)
    (H₂ : DigitallyFiberHomotopic κ τ g h₁ h₂) : DigitallyFiberHomotopic κ τ g h₀ h₂ := by
  rcases H₁ with ⟨hh₀, _, hp₁, m₁, G₁, ⟨hG₁0, hG₁m, hG₁t, hG₁x⟩, hf₁⟩
  rcases H₂ with ⟨_, hh₂, hp₂, m₂, G₂, ⟨hG₂0, hG₂m, hG₂t, hG₂x⟩, hf₂⟩
  let α₁ : T → DigitalIntervalPath κ m₁ := fun x ↦ ⟨fun t ↦ G₁ (x, t), hG₁x x⟩
  let α₂ : T → DigitalIntervalPath κ m₂ := fun x ↦ ⟨fun t ↦ G₂ (x, t), hG₂x x⟩
  have hglue : ∀ x, α₁ x (digitalIntervalEnd m₁) = α₂ x (digitalIntervalZero m₂) := fun x ↦ by
    change G₁ (x, digitalIntervalEnd m₁) = G₂ (x, digitalIntervalZero m₂); rw [hG₁m, hG₂0]
  refine ⟨hh₀, hh₂, hp₁.trans hp₂, m₁ + m₂, fun p ↦ concatPath (α₁ p.1) (α₂ p.1) (hglue p.1) p.2,
    ⟨fun x ↦ by dsimp only; rw [concatPath_zero]; exact hG₁0 x,
      fun x ↦ by dsimp only; rw [concatPath_end]; exact hG₂m x, ?_,
      fun x ↦ (concatPath (α₁ x) (α₂ x) (hglue x)).digitalContinuous⟩, fun x t ↦ ?_⟩
  · intro t; by_cases ht : t.1 ≤ (m₁ : ℤ)
    · exact (funext fun x ↦ concatPath_apply_left (α₁ x) (α₂ x) (hglue x) ht) ▸
        hG₁t ⟨t.1, ⟨t.2.1, ht⟩⟩
    · have ht' : (m₁ : ℤ) ≤ t.1 := by omega
      exact (funext fun x ↦ concatPath_apply_right (α₁ x) (α₂ x) (hglue x) ht') ▸
        hG₂t ⟨t.1 - (m₁ : ℤ), ⟨by omega, by have := t.2.2; push_cast at this; omega⟩⟩
  · dsimp only; by_cases ht : t.1 ≤ (m₁ : ℤ)
    · rw [concatPath_apply_left (α₁ x) (α₂ x) (hglue x) ht]; exact hf₁ x _
    · rw [concatPath_apply_right (α₁ x) (α₂ x) (hglue x) (show (m₁ : ℤ) ≤ t.1 by omega)]
      simp only [α₂, DigitalContinuousMap.coe_mk]
      rw [hf₂]; exact congrFun hp₁.symm x

/-- Digital fiber homotopy equivalence witness between two maps `g₁ : Y₁ → Z`, `g₂ : Y₂ → Z`. -/
def IsDigitalFiberHomotopyEquiv {Y₁ Y₂ : Type*} (κ₁ : SimpleGraph Y₁) (κ₂ : SimpleGraph Y₂)
    (g₁ : Y₁ → Z) (g₂ : Y₂ → Z) (h : Y₁ → Y₂) (k : Y₂ → Y₁) : Prop :=
  DigitalContinuous κ₁ κ₂ h ∧ DigitalContinuous κ₂ κ₁ k ∧
    g₂ ∘ h = g₁ ∧ g₁ ∘ k = g₂ ∧
    DigitallyFiberHomotopic κ₁ κ₁ g₁ (k ∘ h) id ∧
    DigitallyFiberHomotopic κ₂ κ₂ g₂ (h ∘ k) id

/-- Equivalence relation of digital fiber homotopy equivalence over `Z`. -/
def DigitallyFiberHomotopyEquivalent {Y₁ Y₂ : Type*} (κ₁ : SimpleGraph Y₁)
    (κ₂ : SimpleGraph Y₂) (g₁ : Y₁ → Z) (g₂ : Y₂ → Z) : Prop :=
  ∃ (h : Y₁ → Y₂) (k : Y₂ → Y₁), IsDigitalFiberHomotopyEquiv κ₁ κ₂ g₁ g₂ h k

/-- Reflexivity of `DigitallyFiberHomotopyEquivalent`. -/
theorem DigitallyFiberHomotopyEquivalent.refl (κ : SimpleGraph Y) (g : Y → Z) :
    DigitallyFiberHomotopyEquivalent κ κ g g :=
  ⟨id, id, digitalContinuous_id κ, digitalContinuous_id κ, rfl, rfl,
    DigitallyFiberHomotopic.refl (digitalContinuous_id κ),
    DigitallyFiberHomotopic.refl (digitalContinuous_id κ)⟩

/-- Symmetry of `DigitallyFiberHomotopyEquivalent`. -/
theorem DigitallyFiberHomotopyEquivalent.symm {Y₁ Y₂ : Type*} {κ₁ : SimpleGraph Y₁}
    {κ₂ : SimpleGraph Y₂} {g₁ : Y₁ → Z} {g₂ : Y₂ → Z}
    (H : DigitallyFiberHomotopyEquivalent κ₁ κ₂ g₁ g₂) :
    DigitallyFiberHomotopyEquivalent κ₂ κ₁ g₂ g₁ := by
  rcases H with ⟨h, k, hh, hk, h1, h2, hkh, hhk⟩
  exact ⟨k, h, hk, hh, h2, h1, hhk, hkh⟩

/-- Transitivity of `DigitallyFiberHomotopyEquivalent`. -/
theorem DigitallyFiberHomotopyEquivalent.trans {Y₁ Y₂ Y₃ : Type*} {κ₁ : SimpleGraph Y₁}
    {κ₂ : SimpleGraph Y₂} {κ₃ : SimpleGraph Y₃} {g₁ : Y₁ → Z} {g₂ : Y₂ → Z} {g₃ : Y₃ → Z}
    (H₁ : DigitallyFiberHomotopyEquivalent κ₁ κ₂ g₁ g₂)
    (H₂ : DigitallyFiberHomotopyEquivalent κ₂ κ₃ g₂ g₃) :
    DigitallyFiberHomotopyEquivalent κ₁ κ₃ g₁ g₃ := by
  rcases H₁ with ⟨h₁, k₁, hh₁, hk₁, hg₁, hg₂, ⟨_, _, _, m₁, G₁, hG₁, hf₁⟩,
    ⟨_, _, _, n₁, F₁, hF₁, hff₁⟩⟩
  rcases H₂ with ⟨h₂, k₂, hh₂, hk₂, hg₂', hg₃, ⟨_, _, _, m₂, G₂, hG₂, hf₂⟩,
    ⟨_, _, _, n₂, F₂, hF₂, hff₂⟩⟩
  have hg₁_app : ∀ x, g₂ (h₁ x) = g₁ x := congrFun hg₁
  have hg₂_app : ∀ y, g₁ (k₁ y) = g₂ y := congrFun hg₂
  have hg₂'_app : ∀ y, g₃ (h₂ y) = g₂ y := congrFun hg₂'
  have hg₃_app : ∀ z, g₂ (k₂ z) = g₃ z := congrFun hg₃
  refine ⟨h₂ ∘ h₁, k₁ ∘ k₂, hh₂.comp hh₁, hk₁.comp hk₂,
    by rw [← Function.comp_assoc, hg₂', hg₁],
    by rw [← Function.comp_assoc, hg₂, hg₃], ?_, ?_⟩
  · have hleft : DigitallyFiberHomotopic κ₁ κ₁ g₁ ((k₁ ∘ (k₂ ∘ h₂)) ∘ h₁) (k₁ ∘ h₁) := by
      refine ⟨(hk₁.comp (hk₂.comp hh₂)).comp hh₁, hk₁.comp hh₁,
        funext fun x ↦ by
          simp only [Function.comp_apply]
          rw [hg₂_app, hg₃_app, hg₂'_app, hg₁_app, hg₂_app, hg₁_app], m₂,
        fun p ↦ k₁ (G₂ (h₁ p.1, p.2)),
        ⟨fun x ↦ congrArg k₁ (hG₂.1 (h₁ x)), fun x ↦ congrArg k₁ (hG₂.2.1 (h₁ x)),
          fun t ↦ hk₁.comp ((hG₂.2.2.1 t).comp hh₁), fun x ↦ hk₁.comp (hG₂.2.2.2 (h₁ x))⟩,
        fun x t ↦ ?_⟩
      dsimp only
      simp only [Function.comp_apply]
      rw [hg₂_app, hg₂_app]
      exact hf₂ (h₁ x) t
    have hright : DigitallyFiberHomotopic κ₁ κ₁ g₁ (k₁ ∘ h₁) id :=
      ⟨hk₁.comp hh₁, digitalContinuous_id κ₁,
        funext fun x ↦ by
          simp only [Function.comp_apply, id_eq]
          rw [hg₂_app, hg₁_app],
        m₁, G₁, hG₁, hf₁⟩
    exact hleft.trans hright
  · have hleft : DigitallyFiberHomotopic κ₃ κ₃ g₃ ((h₂ ∘ (h₁ ∘ k₁)) ∘ k₂) (h₂ ∘ k₂) := by
      refine ⟨(hh₂.comp (hh₁.comp hk₁)).comp hk₂, hh₂.comp hk₂,
        funext fun x ↦ by
          simp only [Function.comp_apply]
          rw [hg₂'_app, hg₁_app, hg₂_app, hg₃_app, hg₂'_app, hg₃_app], n₁,
        fun p ↦ h₂ (F₁ (k₂ p.1, p.2)),
        ⟨fun x ↦ congrArg h₂ (hF₁.1 (k₂ x)), fun x ↦ congrArg h₂ (hF₁.2.1 (k₂ x)),
          fun t ↦ hh₂.comp ((hF₁.2.2.1 t).comp hk₂), fun x ↦ hh₂.comp (hF₁.2.2.2 (k₂ x))⟩,
        fun x t ↦ ?_⟩
      dsimp only
      simp only [Function.comp_apply]
      rw [hg₂'_app, hg₂'_app]
      exact hff₁ (k₂ x) t
    have hright : DigitallyFiberHomotopic κ₃ κ₃ g₃ (h₂ ∘ k₂) id :=
      ⟨hh₂.comp hk₂, digitalContinuous_id κ₃,
        funext fun x ↦ by
          simp only [Function.comp_apply, id_eq]
          rw [hg₂'_app, hg₃_app],
        n₂, F₂, hF₂, hff₂⟩
    exact hleft.trans hright

end FibrationsAndFiberHomotopy

/-! ### 2. Digital Schwarz Genus, LS-Category, and Digital Topological Complexity -/

section GenusCatAndTC

universe u v u₁ u₂

variable {X : Type*} {Y : Type u} {Z : Type v}
  {ρ : SimpleGraph X} {κ : SimpleGraph Y} {μ : SimpleGraph Z}

private lemma exists_nat_mem_of_sInf_eq_coe {P : ℕ → Prop} {l : ℕ}
    (h : sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ P k} = l) : P l := by
  by_contra hPl
  have hle : ((l + 1 : ℕ) : ℕ∞) ≤ sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ P k} := by
    refine le_sInf fun n hn ↦ ?_
    rcases hn with ⟨k, rfl, hPk⟩
    have hne : k ≠ l := fun heq ↦ hPl (heq ▸ hPk)
    have hlt : l < k := by
      by_contra hle'
      have h1 : (k : ℕ∞) ≤ l := Nat.cast_le.mpr (Nat.le_of_not_lt hle')
      have h2 : (l : ℕ∞) ≤ k := h ▸ sInf_le ⟨k, rfl, hPk⟩
      exact hne (Nat.cast_inj.mp (le_antisymm h1 h2))
    exact Nat.cast_le.mpr hlt
  rw [h] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

private lemma exists_nat_eq_of_iInf_eq_coe {f : ℕ → ℕ∞} {l : ℕ}
    (h : (⨅ m : ℕ, f m) = l) : ∃ m : ℕ, f m = l := by
  by_contra hnone
  push Not at hnone
  have hle : ((l + 1 : ℕ) : ℕ∞) ≤ ⨅ m : ℕ, f m := by
    refine le_iInf fun m ↦ ?_
    have hlm : (l : ℕ∞) ≤ f m := h ▸ iInf_le f m
    cases hfm : f m with
    | top => exact le_top
    | coe k =>
      rw [hfm] at hlm
      have hne : k ≠ l := fun heq ↦ hnone m (by rw [hfm, heq])
      have hlk : l ≤ k := Nat.cast_le.mp hlm
      exact Nat.cast_le.mpr (by omega)
  rw [h] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- Existence of an `l`-set cover of `Z` admitting digitally continuous local sections of `g`. -/
def HasLocalSectionCover (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) (l : ℕ) : Prop :=
  ∃ (W : Fin l → Set Z) (s : ∀ i, W i → Y),
    (⋃ i, W i) = Set.univ ∧
    ∀ i, DigitalContinuous (μ.induce (W i)) κ (s i) ∧ ∀ w : W i, g (s i w) = w.1

/-- Unnormalized digital Schwarz genus $\mathrm{genus}_{\kappa, \mu}(g) \in \mathbb{N}_\infty$. -/
noncomputable def digitalSchwarzGenus (κ : SimpleGraph Y) (μ : SimpleGraph Z)
    (g : Y → Z) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ l : ℕ, (l : ℕ∞) = n ∧ HasLocalSectionCover κ μ g l}

/-- Fibrational-substitute Schwarz genus for an arbitrary digitally continuous map. -/
noncomputable def digitalMapSchwarzGenus (κ : SimpleGraph Y) (μ : SimpleGraph Z)
    (g : Y → Z) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (T : Type (max u v)) (τ : SimpleGraph T) (k : Y → T) (ghat : T → Z),
    IsDigitalFibrationalSubstitute.{u, v, max u v, max u v} κ μ g τ k ghat ∧
      digitalSchwarzGenus τ μ ghat = n}

theorem digitalSchwarzGenus_le_of_hasLocalSectionCover {g : Y → Z} {l : ℕ}
    (h : HasLocalSectionCover κ μ g l) : digitalSchwarzGenus κ μ g ≤ l :=
  sInf_le ⟨l, rfl, h⟩

theorem exists_hasLocalSectionCover_of_digitalSchwarzGenus_eq_coe {g : Y → Z} {l : ℕ}
    (h : digitalSchwarzGenus κ μ g = l) : HasLocalSectionCover κ μ g l :=
  exists_nat_mem_of_sInf_eq_coe h

/-- Existence of a postcomposed map `ψ : Y₁ → Y₂` over `Z` yields `genus(g₂) ≤ genus(g₁)`. -/
theorem digitalSchwarzGenus_le_of_map_over {Y₁ Y₂ : Type*} {κ₁ : SimpleGraph Y₁}
    {κ₂ : SimpleGraph Y₂} {g₁ : Y₁ → Z} {g₂ : Y₂ → Z} {ψ : Y₁ → Y₂}
    (hψ : DigitalContinuous κ₁ κ₂ ψ) (hcomm : g₂ ∘ ψ = g₁) :
    digitalSchwarzGenus κ₂ μ g₂ ≤ digitalSchwarzGenus κ₁ μ g₁ := by
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨l, rfl, W, s, huniv, hsec⟩
  refine sInf_le ⟨l, rfl, W, fun i ↦ ψ ∘ s i, huniv, fun i ↦ ?_⟩
  exact ⟨hψ.comp (hsec i).1, fun w ↦ by
    dsimp only; rw [Function.comp_apply, ← Function.comp_apply (f := g₂) (g := ψ),
      hcomm, (hsec i).2 w]⟩

/-- Digital Schwarz genus is invariant under digital fiber homotopy equivalence. -/
theorem digitalSchwarzGenus_eq_of_digitallyFiberHomotopyEquivalent {Y₁ Y₂ : Type*}
    {κ₁ : SimpleGraph Y₁} {κ₂ : SimpleGraph Y₂} {g₁ : Y₁ → Z} {g₂ : Y₂ → Z}
    (H : DigitallyFiberHomotopyEquivalent κ₁ κ₂ g₁ g₂) :
    digitalSchwarzGenus κ₁ μ g₁ = digitalSchwarzGenus κ₂ μ g₂ := by
  rcases H with ⟨h, k, hh, hk, h1, h2, _, _⟩
  exact le_antisymm (digitalSchwarzGenus_le_of_map_over hk h2)
    (digitalSchwarzGenus_le_of_map_over hh h1)

private theorem digitalSchwarzGenus_le_of_fibrationalSubstitutes {T₁ : Type u₁} {T₂ : Type u₂}
    {τ₁ : SimpleGraph T₁} {τ₂ : SimpleGraph T₂} {g : Y → Z} {k₁ : Y → T₁} {ghat₁ : T₁ → Z}
    {k₂ : Y → T₂} {ghat₂ : T₂ → Z}
    (hs₁ : IsDigitalFibrationalSubstitute.{u, v, u₂, u₁} κ μ g τ₁ k₁ ghat₁)
    (hs₂ : IsDigitalFibrationalSubstitute.{u, v, u₁, u₂} κ μ g τ₂ k₂ ghat₂) :
    digitalSchwarzGenus τ₂ μ ghat₂ ≤ digitalSchwarzGenus τ₁ μ ghat₁ := by
  rcases hs₁ with ⟨hpA, ⟨hjA, qA, hqA, _, hqAjA⟩, hpAjA⟩
  rcases hs₂ with ⟨hpB, ⟨hjB, _⟩, hpBjB⟩
  obtain ⟨m, G, hG0, hGm, hGt, hGa⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hqAjA
  let H : T₁ × Set.Icc (0 : ℤ) m → Z := fun p ↦ ghat₁ (G p)
  have hH : DigitalContinuous (τ₁ □ digitalIntervalGraph 0 m) μ H := by
    rw [digitalContinuous_boxProd_iff]
    exact ⟨fun t ↦ hpA.1.comp (hGt t), fun a ↦ hpA.1.comp (hGa a)⟩
  have h0 : ∀ a, H (a, digitalIntervalZero m) = ghat₂ (k₂ (qA a)) := fun a ↦ by
    simp only [H, hG0, Function.comp_apply]
    have h1 : ghat₂ (k₂ (qA a)) = (ghat₂ ∘ k₂) (qA a) := rfl
    have h2 : ghat₁ (k₁ (qA a)) = (ghat₁ ∘ k₁) (qA a) := rfl
    rw [h1, h2, hpBjB, hpAjA]
  obtain ⟨Ht, hHt, _, hHtp⟩ := hpB.lift (hjB.comp hqA) hH h0
  rw [digitalContinuous_boxProd_iff] at hHt
  refine digitalSchwarzGenus_le_of_map_over (hHt.1 (digitalIntervalEnd m)) (funext fun a ↦ ?_)
  rw [Function.comp_apply, hHtp]; simp only [H, hGm, id_eq]

/-- Any two digital fibrational substitutes of `g` have equal digital Schwarz genus. -/
theorem digitalSchwarzGenus_eq_of_fibrationalSubstitutes {T₁ : Type u₁} {T₂ : Type u₂}
    {τ₁ : SimpleGraph T₁} {τ₂ : SimpleGraph T₂} {g : Y → Z} {k₁ : Y → T₁} {ghat₁ : T₁ → Z}
    {k₂ : Y → T₂} {ghat₂ : T₂ → Z}
    (hs₁ : IsDigitalFibrationalSubstitute.{u, v, u₂, u₁} κ μ g τ₁ k₁ ghat₁)
    (hs₂ : IsDigitalFibrationalSubstitute.{u, v, u₁, u₂} κ μ g τ₂ k₂ ghat₂) :
    digitalSchwarzGenus τ₁ μ ghat₁ = digitalSchwarzGenus τ₂ μ ghat₂ :=
  le_antisymm (digitalSchwarzGenus_le_of_fibrationalSubstitutes hs₂ hs₁)
    (digitalSchwarzGenus_le_of_fibrationalSubstitutes hs₁ hs₂)

/-- For a digital fibration `g`, `digitalMapSchwarzGenus` coincides with `digitalSchwarzGenus`. -/
theorem digitalMapSchwarzGenus_eq_of_isBoxerFibration {g : Y → Z}
    (hg : IsBoxerFibration.{u, v, max u v} κ μ g) :
    digitalMapSchwarzGenus κ μ g = digitalSchwarzGenus κ μ g := by
  let T₀ : Type (max u v) := ULift.{v} Y
  let τ₀ : SimpleGraph T₀ := κ.comap ULift.down
  have hdown : DigitalContinuous τ₀ κ ULift.down :=
    fun _ _ h ↦ Or.inr h
  have hup : DigitalContinuous κ τ₀ ULift.up :=
    fun _ _ h ↦ Or.inr h
  have hsub₀ : IsDigitalFibrationalSubstitute.{u, v, max u v, max u v}
      κ μ g τ₀ ULift.up (g ∘ ULift.down) := by
    refine ⟨⟨hg.1.comp hdown, fun ρ f m H hf hH h0 ↦ ?_⟩,
      ⟨hup, ULift.down, hdown, IsBoxerHomotopic.refl (digitalContinuous_id κ),
        IsBoxerHomotopic.refl (digitalContinuous_id τ₀)⟩, rfl⟩
    obtain ⟨Ht, hHt, hHt0, hHtg⟩ := hg.lift (hdown.comp hf) hH h0
    refine ⟨fun p ↦ ULift.up (Ht p), ?_, fun x ↦ congrArg ULift.up (hHt0 x), hHtg⟩
    rw [digitalContinuous_boxProd_iff] at hHt ⊢
    exact ⟨fun t ↦ hup.comp (hHt.1 t), fun x ↦ hup.comp (hHt.2 x)⟩
  have hgen₀ : digitalSchwarzGenus τ₀ μ (g ∘ ULift.down) = digitalSchwarzGenus κ μ g :=
    le_antisymm (digitalSchwarzGenus_le_of_map_over hup rfl)
      (digitalSchwarzGenus_le_of_map_over hdown rfl)
  refine le_antisymm (sInf_le ⟨T₀, τ₀, ULift.up, g ∘ ULift.down, hsub₀, hgen₀⟩) ?_
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨T, τ, k, ghat, hsub, rfl⟩
  rw [digitalSchwarzGenus_eq_of_fibrationalSubstitutes hsub hsub₀, hgen₀]

/-- Existence of an `l`-set cover of `Y` by subsets `κ`-contractible in `Y`. -/
def HasContractibleCover (κ : SimpleGraph Y) (l : ℕ) : Prop :=
  ∃ V : Fin l → Set Y, (⋃ i, V i) = Set.univ ∧ ∀ i, IsBoxerContractibleIn κ (V i)

/-- Unnormalized digital Lusternik–Schnirelmann category
$\mathrm{cat}_\kappa(Y) \in \mathbb{N}_\infty$. -/
noncomputable def digitalCat (κ : SimpleGraph Y) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ l : ℕ, (l : ℕ∞) = n ∧ HasContractibleCover κ l}

theorem digitalCat_le_of_hasContractibleCover {l : ℕ} (h : HasContractibleCover κ l) :
    digitalCat κ ≤ l := sInf_le ⟨l, rfl, h⟩

theorem exists_hasContractibleCover_of_digitalCat_eq_coe {l : ℕ} (h : digitalCat κ = l) :
    HasContractibleCover κ l := exists_nat_mem_of_sInf_eq_coe h

/-- Existence of an `l`-set cover of `Y` on each piece of which `g` is nullhomotopic. -/
def HasMapContractibleCover (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) (l : ℕ) : Prop :=
  ∃ V : Fin l → Set Y, (⋃ i, V i) = Set.univ ∧
    ∀ i, V i = ∅ ∨
      ∃ z₀ : Z, IsBoxerHomotopic (κ.induce (V i)) μ ((V i).domRestrict g) (fun _ ↦ z₀)

/-- Unnormalized digital LS-category $\mathrm{cat}_{\kappa, \mu}(g) \in \mathbb{N}_\infty$
of a map. -/
noncomputable def digitalMapCat (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ l : ℕ, (l : ℕ∞) = n ∧ HasMapContractibleCover κ μ g l}

/-- For `g = id`, `digitalMapCat` coincides with `digitalCat`. -/
theorem digitalMapCat_id (κ : SimpleGraph Y) : digitalMapCat κ κ id = digitalCat κ := rfl

/-- Endpoint evaluation map $\pi_m(\alpha) = (\alpha(0),
  \alpha(m))$ on `DigitalIntervalPath κ m`. -/
def pathEndpointEval (κ : SimpleGraph Y) (m : ℕ) (α : DigitalIntervalPath κ m) : Y × Y :=
  (α (digitalIntervalZero m), α (digitalIntervalEnd m))

@[simp] theorem pathEndpointEval_apply (κ : SimpleGraph Y) (m : ℕ) (α : DigitalIntervalPath κ m) :
    pathEndpointEval κ m α = (α (digitalIntervalZero m), α (digitalIntervalEnd m)) := rfl

/-- `pathEndpointEval κ m` is `(pathSpaceGraph κ m, κ ⊠ κ)`-digitally continuous. -/
theorem isDigitallyContinuous_pathEndpointEval (κ : SimpleGraph Y) (m : ℕ) :
    DigitalContinuous (pathSpaceGraph κ m) (κ ⊠ κ) (pathEndpointEval κ m) :=
  (digitalContinuous_fnEvalAt _ κ (digitalIntervalZero m)).prodMk
    (digitalContinuous_fnEvalAt _ κ (digitalIntervalEnd m))

/-- Fixed-step digital topological complexity $\mathrm{TC}_m(Y, \kappa) \in \mathbb{N}_\infty$. -/
noncomputable def digitalTCAt (κ : SimpleGraph Y) (m : ℕ) : ℕ∞ :=
  digitalSchwarzGenus (pathSpaceGraph κ m) (κ ⊠ κ) (pathEndpointEval κ m)

/-- Stabilizing Karaca–Is digital topological complexity
$\mathrm{TC}(Y, \kappa) \in \mathbb{N}_\infty$. -/
noncomputable def digitalTC (κ : SimpleGraph Y) : ℕ∞ :=
  ⨅ m : ℕ, digitalTCAt κ m

theorem digitalTC_le_digitalTCAt (κ : SimpleGraph Y) (m : ℕ) :
    digitalTC κ ≤ digitalTCAt κ m := iInf_le (digitalTCAt κ) m

theorem digitalTC_le_of_hasLocalSectionCover {m l : ℕ}
    (h : HasLocalSectionCover (pathSpaceGraph κ m) (κ ⊠ κ) (pathEndpointEval κ m) l) :
    digitalTC κ ≤ l :=
  (digitalTC_le_digitalTCAt κ m).trans (digitalSchwarzGenus_le_of_hasLocalSectionCover h)

theorem exists_hasLocalSectionCover_of_digitalTC_eq_coe {l : ℕ} (h : digitalTC κ = l) :
    ∃ m : ℕ, HasLocalSectionCover (pathSpaceGraph κ m) (κ ⊠ κ) (pathEndpointEval κ m) l := by
  obtain ⟨m, hm⟩ := exists_nat_eq_of_iInf_eq_coe h
  exact ⟨m, exists_hasLocalSectionCover_of_digitalSchwarzGenus_eq_coe hm⟩

/-- Terminal-step padding makes `digitalTCAt κ m` antitone in `m`. -/
theorem digitalTCAt_anti (κ : SimpleGraph Y) {m m' : ℕ} (hmm' : m ≤ m') :
    digitalTCAt κ m' ≤ digitalTCAt κ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  refine digitalSchwarzGenus_le_of_map_over (digitalContinuous_padPathRight κ m k)
    (funext fun α ↦ Prod.ext (Digital.padPathRight_zero α k) (Digital.padPathRight_end α k))

/-- `digitalTC κ` equals the infimum over covers with arbitrary finite step lengths `m i`. -/
theorem digitalTC_eq_sInf_variable_step (κ : SimpleGraph Y) :
    digitalTC κ = sInf {n : ℕ∞ | ∃ (l : ℕ) (m : Fin l → ℕ) (W : Fin l → Set (Y × Y))
      (s : ∀ i, W i → DigitalIntervalPath κ (m i)),
      (l : ℕ∞) = n ∧ (⋃ i, W i) = Set.univ ∧
      ∀ i, DigitalContinuous ((κ ⊠ κ).induce (W i)) (pathSpaceGraph κ (m i)) (s i) ∧
        ∀ w : W i, pathEndpointEval κ (m i) (s i w) = w.1} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun n hn ↦ ?_
    rcases hn with ⟨l, m, W, s, rfl, huniv, hsec⟩
    let M : ℕ := Finset.univ.sup m
    have hmM : ∀ i, m i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
    let k : Fin l → ℕ := fun i ↦ M - m i
    have hmk : ∀ i, m i + k i = M := fun i ↦ Nat.add_sub_cancel' (hmM i)
    refine (digitalTC_le_digitalTCAt κ M).trans (digitalSchwarzGenus_le_of_hasLocalSectionCover
      ⟨W, fun i w ↦ (hmk i) ▸ padPathRight (s i w) (k i), huniv, fun i ↦ ?_⟩)
    have hpad : DigitalContinuous ((κ ⊠ κ).induce (W i))
        (pathSpaceGraph κ (m i + k i)) (fun w ↦ padPathRight (s i w) (k i)) :=
      (digitalContinuous_padPathRight κ (m i) (k i)).comp (hsec i).1
    have hcast : ∀ (d : ℕ) (hd : m i + k i = d),
        DigitalContinuous ((κ ⊠ κ).induce (W i)) (pathSpaceGraph κ d)
          (fun w ↦ hd ▸ padPathRight (s i w) (k i)) := by
      rintro _ rfl; exact hpad
    refine ⟨hcast M (hmk i), fun w ↦ ?_⟩
    have hev : ∀ (d : ℕ) (hd : m i + k i = d),
        pathEndpointEval κ d (hd ▸ padPathRight (s i w) (k i)) = w.1 := by
      rintro _ rfl
      rw [pathEndpointEval_apply, padPathRight_zero, padPathRight_end]
      exact (hsec i).2 w
    exact hev M (hmk i)
  · refine le_iInf fun m ↦ le_sInf fun n hn ↦ ?_
    rcases hn with ⟨l, rfl, W, s, huniv, hsec⟩
    exact sInf_le ⟨l, fun _ ↦ m, W, s, rfl, huniv, hsec⟩

end GenusCatAndTC

/-! ### 3. Genus–Category Identity, Contractibility Criterion, Homotopy Invariance & $S_D^1$ -/

section CoreTheoremsAndCircle

universe u v

variable {X : Type*} {Y : Type u} {Z : Type v}
  {ρ : SimpleGraph X} {κ : SimpleGraph Y} {μ : SimpleGraph Z}

/-- For a digital fibration `g : Y → Z` over a connected base with `Y` nonempty,
`genus(g) ≤ cat(Z)`. -/
theorem digitalSchwarzGenus_le_digitalCat {g : Y → Z} (hg : IsBoxerFibration.{u, v, v} κ μ g)
    (hconn : Connected μ) [Nonempty Y] :
    digitalSchwarzGenus κ μ g ≤ digitalCat μ := by
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨l, rfl, W, huniv, hcontr⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hsurj : Function.Surjective g := fun z ↦ by
    obtain ⟨m, α, hα0, hαm⟩ := (Digital.connected_iff_exists_intervalPath.mp hconn).2 (g y₀) z
    obtain ⟨Ht, _, _, hHtg⟩ := hg.lift (m := m) (H := fun p : PUnit × Set.Icc (0 : ℤ) m ↦ α p.2)
      (digitalContinuous_const (⊤ : SimpleGraph PUnit) κ y₀)
      (by rw [digitalContinuous_boxProd_iff]
          exact ⟨fun t ↦ digitalContinuous_const (⊤ : SimpleGraph PUnit) μ (α t),
            fun _ ↦ α.digitalContinuous⟩)
      (fun _ ↦ hα0)
    exact ⟨Ht (PUnit.unit, digitalIntervalEnd m), by rw [hHtg]; exact hαm⟩
  have hsec : ∀ i : Fin l, ∃ s : W i → Y,
      DigitalContinuous (μ.induce (W i)) κ s ∧ ∀ w : W i, g (s w) = w.1 := by
    intro i
    rcases hcontr i with hWi | ⟨z₀, hKz⟩
    · have hemp : ∀ w : W i, False := fun w ↦ by rw [hWi] at w; exact Set.notMem_empty w.1 w.2
      exact ⟨fun w ↦ (hemp w).elim, fun w ↦ (hemp w).elim, fun w ↦ (hemp w).elim⟩
    · obtain ⟨m, K, hK0, hKm, hKt, hKw⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hKz
      obtain ⟨yᵢ, hyᵢ⟩ := hsurj z₀
      let Krev : W i × Set.Icc (0 : ℤ) m → Z := fun p ↦ K (p.1, reverseInterval m p.2)
      have hKrev : DigitalContinuous ((μ.induce (W i)) □ digitalIntervalGraph 0 m) μ Krev := by
        rw [digitalContinuous_boxProd_iff]
        exact ⟨fun t ↦ hKt (reverseInterval m t),
          fun w ↦ (hKw w).comp (Iso.digitalContinuous (reverseIntervalIso m))⟩
      obtain ⟨Ht, hHt, _, hHtg⟩ := hg.lift (digitalContinuous_const _ κ yᵢ) hKrev
        (fun w ↦ by dsimp only [Krev]; rw [reverseInterval_zero, hKm w, hyᵢ])
      rw [digitalContinuous_boxProd_iff] at hHt
      refine ⟨fun w ↦ Ht (w, digitalIntervalEnd m), hHt.1 (digitalIntervalEnd m), fun w ↦ ?_⟩
      rw [hHtg]; simp only [Krev, reverseInterval_end, hK0]
  choose s hs hgs using hsec
  exact digitalSchwarzGenus_le_of_hasLocalSectionCover ⟨W, s, huniv, fun i ↦ ⟨hs i, hgs i⟩⟩

/-- When `Y` is digitally contractible, any digital fibration `g : Y → Z` over a connected base
satisfies `genus(g) = cat(Z)`. -/
theorem digitalSchwarzGenus_eq_digitalCat_of_contractible {g : Y → Z}
    (hg : IsBoxerFibration.{u, v, v} κ μ g) (hconn : Connected μ)
    (hcontr : IsBoxerContractible κ) :
    digitalSchwarzGenus κ μ g = digitalCat μ := by
  rcases hcontr with ⟨hne, y₀, hFy₀⟩
  obtain ⟨m, F, hF0, hFm, hFt, hFy⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hFy₀
  have : Nonempty Y := hne
  refine le_antisymm (digitalSchwarzGenus_le_digitalCat hg hconn) (le_sInf fun n hn ↦ ?_)
  rcases hn with ⟨l, rfl, W, s, huniv, hsec⟩
  refine digitalCat_le_of_hasContractibleCover ⟨W, huniv, fun i ↦ Or.inr ⟨g y₀, ?_⟩⟩
  refine isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
    ⟨m, fun p ↦ g (F (s i p.1, p.2)), fun w ↦ ?_, fun w ↦ ?_,
    fun t ↦ hg.1.comp ((hFt t).comp (hsec i).1), fun w ↦ hg.1.comp (hFy (s i w))⟩
  · dsimp only; rw [hF0]; exact (hsec i).2 w
  · dsimp only; rw [hFm]

/-- `digitalCat κ = 1` if and only if `(Y, κ)` is digitally contractible. -/
theorem digitalCat_eq_one_iff (κ : SimpleGraph Y) :
    digitalCat κ = 1 ↔ IsBoxerContractible κ := by
  constructor
  · intro h
    obtain ⟨V, huniv, hV⟩ := exists_hasContractibleCover_of_digitalCat_eq_coe (l := 1) h
    have hV0 : V 0 = Set.univ := by
      ext y; simpa using congrFun (congrArg Membership.mem huniv) y
    rcases hV 0 with hemp | ⟨y₀, hGy₀⟩
    · have hle0 : digitalCat κ ≤ 0 := digitalCat_le_of_hasContractibleCover
        ⟨Fin.elim0, by rw [← hV0, hemp]; simp, fun i ↦ Fin.elim0 i⟩
      rw [h] at hle0; exact absurd hle0 (by decide)
    · obtain ⟨m, G, hG0, hGm, hGt, hGv⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hGy₀
      let e : Y ≃ V 0 := ⟨fun y ↦ ⟨y, hV0 ▸ Set.mem_univ y⟩, Subtype.val, fun _ ↦ rfl,
        fun _ ↦ Subtype.ext rfl⟩
      have he : DigitalContinuous κ (κ.induce (V 0)) e :=
        fun _ _ huv ↦ Or.inr huv
      refine ⟨⟨y₀⟩, y₀, isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
        ⟨m, fun p ↦ G (e p.1, p.2), fun y ↦ hG0 (e y), fun y ↦ hGm (e y),
        fun t ↦ (hGt t).comp he, fun y ↦ hGv (e y)⟩⟩
  · rintro ⟨⟨y₀⟩, z₀, hcontr⟩
    refine le_antisymm (digitalCat_le_of_hasContractibleCover
      ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦ Or.inr ⟨z₀, ?_⟩⟩) ?_
    · exact hcontr.comp_right (digitalContinuous_subtypeVal κ Set.univ)
    · refine le_sInf fun n hn ↦ ?_
      rcases hn with ⟨l, rfl, V, huniv, _⟩
      have hl : 0 < l := by
        by_contra hl0
        have hlz : l = 0 := Nat.eq_zero_of_not_pos hl0
        subst hlz
        have := congrFun (congrArg Membership.mem huniv) y₀
        simp at this
      exact Nat.cast_le.mpr hl

/-- For every digital image `(Y, κ)`, `cat(Y) ≤ TC(Y, κ)`. -/
theorem digitalCat_le_digitalTC (κ : SimpleGraph Y) :
    digitalCat κ ≤ digitalTC κ := by
  refine le_iInf fun m ↦ le_sInf fun n hn ↦ ?_
  rcases hn with ⟨l, rfl, W, s, huniv, hsec⟩
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    let V : Fin l → Set Y := fun i ↦ {y : Y | (y, y₀) ∈ W i}
    have hVuniv : (⋃ i, V i) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, V]
      have hy : (y, y₀) ∈ (⋃ i, W i) := huniv ▸ Set.mem_univ (y, y₀)
      simpa using hy
    refine digitalCat_le_of_hasContractibleCover ⟨V, hVuniv, fun i ↦ Or.inr ⟨y₀, ?_⟩⟩
    let j : V i → W i := fun v ↦ ⟨(v.1, y₀), v.2⟩
    have hj : DigitalContinuous (κ.induce (V i)) ((κ ⊠ κ).induce (W i)) j :=
      ((digitalContinuous_subtypeVal κ (V i)).prodMk
        (digitalContinuous_const _ _ y₀)).codRestrict (W i) (fun v ↦ v.2)
    refine isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
      ⟨m, fun p ↦ s i (j p.1) p.2, fun v ↦ ?_, fun v ↦ ?_, fun t ↦ ?_,
      fun v ↦ (s i (j v)).digitalContinuous⟩
    · exact congrArg Prod.fst ((hsec i).2 (j v))
    · exact congrArg Prod.snd ((hsec i).2 (j v))
    · exact (digitalContinuous_fnEvalAt _ κ t).comp ((hsec i).1.comp hj)
  · rw [not_nonempty_iff] at hY
    refine digitalCat_le_of_hasContractibleCover
      ⟨fun _ ↦ (∅ : Set Y), by ext y; exact (hY.false y).elim, fun _ ↦ Or.inl rfl⟩

/-- Every strongly digitally contractible image `(Y, κ)` has `TC(Y, κ) = 1`. -/
theorem digitalTC_eq_one_of_contractible (hcontr : DigitalContractible κ) :
    digitalTC κ = 1 := by
  rcases hcontr with ⟨z₀, m, H, hH, hH0, hHm⟩
  let α₁ : Y × Y → DigitalIntervalPath κ m := fun p ↦
    ⟨fun t ↦ H (p.1, t), hH.comp ((digitalContinuous_const _ _ p.1).prodMk
      (digitalContinuous_id _))⟩
  let α₂ : Y × Y → DigitalIntervalPath κ m := fun p ↦
    ⟨fun t ↦ H (p.2, t), hH.comp ((digitalContinuous_const _ _ p.2).prodMk
      (digitalContinuous_id _))⟩
  have hα₁ : DigitalContinuous (κ ⊠ κ) (pathSpaceGraph κ m) α₁ :=
    digitalContinuous_iff_adjOrEq.mpr fun _ _ hp ↦ digitalFnGraph_adjOrEq_iff.mpr fun t₁ t₂ ht ↦
      hH.map_adjOrEq (strongProd_adjOrEq_iff.mpr
        ⟨(strongProd_adjOrEq_iff.mp
          (adjOrEq_iff.mpr (Or.inl hp))).1, ht⟩)
  have hα₂ : DigitalContinuous (κ ⊠ κ) (pathSpaceGraph κ m) α₂ :=
    digitalContinuous_iff_adjOrEq.mpr fun _ _ hp ↦ digitalFnGraph_adjOrEq_iff.mpr fun t₁ t₂ ht ↦
      hH.map_adjOrEq (strongProd_adjOrEq_iff.mpr
        ⟨(strongProd_adjOrEq_iff.mp
          (adjOrEq_iff.mpr (Or.inl hp))).2, ht⟩)
  let s : Y × Y → DigitalIntervalPath κ (m + m) := fun p ↦
    concatPath (α₁ p) (reversePath (α₂ p)) (by simp [α₁, α₂, hHm])
  have hs : DigitalContinuous (κ ⊠ κ) (pathSpaceGraph κ (m + m)) s :=
    digitalContinuous_concatPath hα₁ ((digitalContinuous_reversePath κ m).comp hα₂)
      (fun p ↦ by simp [α₁, α₂, hHm])
  have h1 : digitalTC κ ≤ 1 := digitalTC_le_of_hasLocalSectionCover
    ⟨fun _ ↦ Set.univ, fun _ w ↦ s w.1, Set.iUnion_const Set.univ, fun _ ↦
      ⟨hs.comp (digitalContinuous_subtypeVal _ Set.univ), fun w ↦ Prod.ext
        (by dsimp [s, α₁]; rw [concatPath_zero]; exact hH0 w.1.1)
        (by dsimp [s, α₂]; rw [concatPath_end, reversePath_end]; exact hH0 w.1.2)⟩⟩
  have : Nonempty Y := ⟨z₀⟩
  have h2 : (1 : ℕ∞) ≤ digitalTC κ := by
    have hcat1 : digitalCat κ = 1 :=
      (digitalCat_eq_one_iff κ).mpr
        (DigitalContractible.isBoxerContractible ⟨z₀, m, H, hH, hH0, hHm⟩)
    exact hcat1 ▸ digitalCat_le_digitalTC κ
  exact le_antisymm h1 h2

/-- Triviality criterion: `TC(Y, κ) = 1` iff `(Y, κ)` is digitally connected and strongly
digitally contractible. -/
theorem digitalTC_eq_one_iff (κ : SimpleGraph Y) :
    digitalTC κ = 1 ↔ Connected κ ∧ DigitalContractible κ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hc⟩ ↦ digitalTC_eq_one_of_contractible hc⟩
  obtain ⟨m, W, s, huniv, hsec⟩ := exists_hasLocalSectionCover_of_digitalTC_eq_coe (l := 1) h
  have hW0 : W 0 = Set.univ := by
    ext p; simpa using congrFun (congrArg Membership.mem huniv) p
  have hne : Nonempty Y := by
    by_contra hne'
    rw [not_nonempty_iff] at hne'
    have h0 : digitalTCAt κ m = 0 := le_antisymm (digitalSchwarzGenus_le_of_hasLocalSectionCover
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by ext p; exact (hne'.false p.1).elim,
        fun i ↦ Fin.elim0 i⟩) bot_le
    have hle0 : digitalTC κ ≤ 0 := (digitalTC_le_digitalTCAt κ m).trans (le_of_eq h0)
    rw [h] at hle0; exact absurd hle0 (by decide)
  have hconn : Connected κ := Digital.connected_iff_exists_intervalPath.mpr ⟨hne, fun u v ↦ by
    let w : W 0 := ⟨(u, v), hW0 ▸ Set.mem_univ (u, v)⟩
    exact ⟨m, s 0 w, congrArg Prod.fst ((hsec 0).2 w), congrArg Prod.snd ((hsec 0).2 w)⟩⟩
  obtain ⟨y₀⟩ := hne
  let j : Y → W 0 := fun u ↦ ⟨(u, y₀), hW0 ▸ Set.mem_univ (u, y₀)⟩
  have hj : DigitalContinuous κ ((κ ⊠ κ).induce (W 0)) j :=
    ((digitalContinuous_id κ).prodMk (digitalContinuous_const _ _ y₀)).codRestrict
      (W 0) (fun u ↦ hW0 ▸ Set.mem_univ (u, y₀))
  let Φ : DigitalContinuousMap κ (pathSpaceGraph κ m) := ⟨fun u ↦ s 0 (j u), (hsec 0).1.comp hj⟩
  exact ⟨hconn, y₀, m, DigitalContinuousMap.uncurry Φ,
    (DigitalContinuousMap.uncurry Φ).digitalContinuous,
    fun u ↦ congrArg Prod.fst ((hsec 0).2 (j u)),
    fun u ↦ congrArg Prod.snd ((hsec 0).2 (j u))⟩

/-- Digital LS-category is monotone under digital homotopy domination. -/
theorem digitalCat_le_of_domination {f : X → Y} {g : Y → X}
    (hf : DigitalContinuous ρ κ f) (hg : DigitalContinuous κ ρ g)
    (hdom : IsBoxerHomotopic ρ ρ (g ∘ f) id) :
    digitalCat ρ ≤ digitalCat κ := by
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨l, rfl, V, huniv, hV⟩
  let U : Fin l → Set X := fun i ↦ f ⁻¹' V i
  have hUuniv : (⋃ i, U i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, U]
    have hx : f x ∈ (⋃ i, V i) := huniv ▸ Set.mem_univ (f x)
    simpa using hx
  refine digitalCat_le_of_hasContractibleCover ⟨U, hUuniv, fun i ↦ ?_⟩
  rcases hV i with hVi | ⟨y₀, hKy₀⟩
  · left; ext x; simp [U, hVi]
  · right; refine ⟨g y₀, ?_⟩
    have h1 : IsBoxerHomotopic (ρ.induce (U i)) ρ Subtype.val ((g ∘ f) ∘ Subtype.val) :=
      hdom.symm.comp_right (digitalContinuous_subtypeVal ρ (U i))
    let fU : U i → V i := (V i).codRestrict (f ∘ Subtype.val) (fun x ↦ x.2)
    have hfU : DigitalContinuous (ρ.induce (U i)) (κ.induce (V i)) fU :=
      (hf.comp (digitalContinuous_subtypeVal ρ (U i))).codRestrict (V i) (fun x ↦ x.2)
    have h2 : IsBoxerHomotopic (ρ.induce (U i)) ρ ((g ∘ f) ∘ Subtype.val) (fun _ ↦ g y₀) :=
      (IsBoxerHomotopic.comp_left hg hKy₀).comp_right hfU
    exact h1.trans h2

/-- Digital topological complexity is monotone under strong digital homotopy domination. -/
theorem digitalTC_le_of_domination {f : X → Y} {g : Y → X}
    (hf : DigitalContinuous ρ κ f) (hg : DigitalContinuous κ ρ g)
    (hdom : Digital.DigitalHomotopic ρ ρ (g ∘ f) id) :
    digitalTC ρ ≤ digitalTC κ := by
  rcases hdom with ⟨k, H, hH, hH0, hHk⟩
  have hHx : ∀ x, DigitalContinuous (digitalIntervalGraph 0 k) ρ (fun t ↦ H (x, t)) :=
    fun x ↦ hH.comp ((digitalContinuous_const _ _ x).prodMk (digitalContinuous_id _))
  refine le_iInf fun m ↦ le_sInf fun n hn ↦ ?_
  rcases hn with ⟨l, rfl, W, s, huniv, hsec⟩
  let Wtilde : Fin l → Set (X × X) := fun i ↦ (Prod.map f f) ⁻¹' W i
  have hWuniv : (⋃ i, Wtilde i) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Wtilde]
    have hp : Prod.map f f p ∈ (⋃ i, W i) := huniv ▸ Set.mem_univ (Prod.map f f p)
    exact Set.mem_iUnion.mp hp
  let fg : DigitalContinuousMap κ ρ := ⟨g, hg⟩
  refine digitalTC_le_of_hasLocalSectionCover
    ⟨Wtilde, fun i w ↦ concatPath
      (concatPath (reversePath ⟨fun t ↦ H (w.1.1, t), hHx w.1.1⟩)
        (mapPath fg m (s i ⟨(f w.1.1, f w.1.2), w.2⟩))
        (by
          change H (w.1.1, reverseInterval k (digitalIntervalEnd k)) =
            g (s i ⟨(f w.1.1, f w.1.2), w.2⟩ (digitalIntervalZero m))
          rw [reverseInterval_end, hH0]
          exact congrArg g (congrArg Prod.fst ((hsec i).2 ⟨(f w.1.1, f w.1.2), w.2⟩)).symm))
      ⟨fun t ↦ H (w.1.2, t), hHx w.1.2⟩
      (by
        rw [concatPath_end]
        change g (s i ⟨(f w.1.1, f w.1.2), w.2⟩ (digitalIntervalEnd m)) =
          H (w.1.2, digitalIntervalZero k)
        rw [hH0]
        exact congrArg g (congrArg Prod.snd ((hsec i).2 ⟨(f w.1.1, f w.1.2), w.2⟩))),
      hWuniv, fun i ↦ ⟨?_, fun w ↦ Prod.ext ?_ ?_⟩⟩
  · let ff : Wtilde i → W i :=
      (W i).codRestrict ((Prod.map f f) ∘ Subtype.val) (fun w ↦ w.2)
    have hff : DigitalContinuous ((ρ ⊠ ρ).induce (Wtilde i)) ((κ ⊠ κ).induce (W i)) ff :=
      ((hf.prodMap hf).comp (digitalContinuous_subtypeVal _ (Wtilde i))).codRestrict
        (W i) (fun w ↦ w.2)
    have hH1 : DigitalContinuous ((ρ ⊠ ρ).induce (Wtilde i)) (pathSpaceGraph ρ k)
        (fun w ↦ reversePath ⟨fun t ↦ H (w.1.1, t), hHx w.1.1⟩) :=
      (digitalContinuous_reversePath ρ k).comp
        (digitalContinuous_iff_adjOrEq.mpr fun w₁ w₂ hw ↦
          digitalFnGraph_adjOrEq_iff.mpr fun t₁ t₂
      ht ↦
        hH.map_adjOrEq (strongProd_adjOrEq_iff.mpr
          ⟨(strongProd_adjOrEq_iff.mp
            (adjOrEq_iff.mpr (Or.inl hw))).1, ht⟩))
    have hMid : DigitalContinuous ((ρ ⊠ ρ).induce (Wtilde i)) (pathSpaceGraph ρ m)
        (fun w ↦ mapPath fg m (s i (ff w))) :=
      (digitalContinuous_mapPath fg m).comp ((hsec i).1.comp hff)
    have hH2 : DigitalContinuous ((ρ ⊠ ρ).induce (Wtilde i)) (pathSpaceGraph ρ k)
        (fun w ↦ ⟨fun t ↦ H (w.1.2, t), hHx w.1.2⟩) :=
      digitalContinuous_iff_adjOrEq.mpr fun w₁ w₂ hw ↦
      digitalFnGraph_adjOrEq_iff.mpr fun t₁ t₂ ht ↦
        hH.map_adjOrEq (strongProd_adjOrEq_iff.mpr
          ⟨(strongProd_adjOrEq_iff.mp
            (adjOrEq_iff.mpr (Or.inl hw))).2, ht⟩)
    exact digitalContinuous_concatPath (digitalContinuous_concatPath hH1 hMid _) hH2 _
  · dsimp only [pathEndpointEval]; rw [concatPath_zero, concatPath_zero,
      reversePath_zero]; exact hHk w.1.1
  · dsimp only [pathEndpointEval]; rw [concatPath_end]; exact hHk w.1.2

/-- Digital LS-category is invariant under digital homotopy equivalence. -/
theorem digitalCat_eq_of_homotopyEquiv (h : IsDigitalHomotopyEquiv ρ κ) :
    digitalCat ρ = digitalCat κ := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg⟩
  exact le_antisymm (digitalCat_le_of_domination hf hg hgf)
    (digitalCat_le_of_domination hg hf hfg)

/-- Digital topological complexity is invariant under strong digital homotopy equivalence. -/
theorem digitalTC_eq_of_homotopyEquiv {f : X → Y} {g : Y → X}
    (hf : DigitalContinuous ρ κ f) (hg : DigitalContinuous κ ρ g)
    (hgf : Digital.DigitalHomotopic ρ ρ (g ∘ f) id)
    (hfg : Digital.DigitalHomotopic κ κ (f ∘ g) id) :
    digitalTC ρ = digitalTC κ :=
  le_antisymm (digitalTC_le_of_domination hf hg hgf)
    (digitalTC_le_of_domination hg hf hfg)

/-- Digital topological complexity is invariant under digital isomorphism. -/
theorem digitalTC_eq_of_iso {f : X → Y} (hf : IsDigitalIso ρ κ f) :
    digitalTC ρ = digitalTC κ := by
  rcases hf with ⟨hbij, hfc, hinv⟩
  obtain ⟨g, hgl, hgr⟩ := Function.bijective_iff_has_inverse.mp hbij
  refine digitalTC_eq_of_homotopyEquiv hfc (hinv g hgl hgr) ?_ ?_
  · rw [show g ∘ f = id from funext hgl]
    exact Digital.DigitalHomotopic.refl (digitalContinuous_id ρ)
  · rw [show f ∘ g = id from funext hgr]
    exact Digital.DigitalHomotopic.refl (digitalContinuous_id κ)

/-- The digital $1$-sphere `(digitalSphereGraph 1 2)` with $8$-adjacency is digitally
$8$-contractible in $3$ steps. -/
theorem isDigitallyContractible_digitalSphereGraph_one_c8 :
    IsBoxerContractible (digitalSphereGraph 1 2) := by
  let p₀ : digitalSphereSet 1 := ⟨![1, 0], fun i ↦ by fin_cases i <;> decide,
    fun h ↦ by have := congrFun h 0; simp at this⟩
  let f1 : digitalSphereSet 1 → digitalSphereSet 1 := fun x ↦
    ⟨![if x.1 0 = -1 ∧ x.1 1 = -1 then 0 else x.1 0, x.1 1], fun i ↦ by
      have h0 := Set.mem_Icc.mp (x.2.1 0); have h1 := Set.mem_Icc.mp (x.2.1 1)
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc] <;>
        (try split_ifs) <;> omega,
      fun h ↦ by
        have h0 := congrFun h 0; have h1 := congrFun h 1
        have hx0 := Set.mem_Icc.mp (x.2.1 0); have hx1 := Set.mem_Icc.mp (x.2.1 1)
        simp at h0 h1; apply x.2.2; ext i; fin_cases i <;> simp <;> omega⟩
  let f2 : digitalSphereSet 1 → digitalSphereSet 1 := fun x ↦
    ⟨![if x.1 0 = -1 then 0 else if x.1 1 = -1 then 1 else x.1 0,
       if x.1 0 = -1 then 1 else if x.1 1 = -1 then 0 else x.1 1], fun i ↦ by
      have h0 := Set.mem_Icc.mp (x.2.1 0); have h1 := Set.mem_Icc.mp (x.2.1 1)
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc] <;>
        split_ifs <;> omega,
      fun h ↦ by
        have h0 := congrFun h 0; have h1 := congrFun h 1
        have hx0 := Set.mem_Icc.mp (x.2.1 0); have hx1 := Set.mem_Icc.mp (x.2.1 1)
        simp at h0 h1
        split_ifs at h0 h1 <;> apply x.2.2 <;> ext i <;> fin_cases i <;> simp <;> omega⟩
  have hf1_cont : DigitalContinuous (digitalSphereGraph 1 2) (digitalSphereGraph 1 2) f1 :=
    digitalContinuous_iff_adjOrEq.mpr fun x y hxy ↦ by
    rw [adjOrEq_iff, digitalSphereGraph_adj, digitalGridGraph_self_adj]
    rw [digitalSphereGraph_adj, digitalGridGraph_self_adj] at hxy
    by_cases heq : f1 x = f1 y
    · exact Or.inr heq
    · refine Or.inl ⟨Subtype.coe_ne_coe.mpr heq, fun i ↦ ?_⟩
      have hx0 := Set.mem_Icc.mp (x.2.1 0); have hx1 := Set.mem_Icc.mp (x.2.1 1)
      have hy0 := Set.mem_Icc.mp (y.2.1 0); have hy1 := Set.mem_Icc.mp (y.2.1 1)
      have hd0 := hxy.2 0; have hd1 := hxy.2 1
      fin_cases i <;> dsimp only [f1] <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        (try split_ifs) <;> omega
  have hf2_cont : DigitalContinuous (digitalSphereGraph 1 2) (digitalSphereGraph 1 2) f2 :=
    digitalContinuous_iff_adjOrEq.mpr fun x y hxy ↦ by
    rw [adjOrEq_iff, digitalSphereGraph_adj, digitalGridGraph_self_adj]
    rw [digitalSphereGraph_adj, digitalGridGraph_self_adj] at hxy
    by_cases heq : f2 x = f2 y
    · exact Or.inr heq
    · refine Or.inl ⟨Subtype.coe_ne_coe.mpr heq, fun i ↦ ?_⟩
      have hx0 := Set.mem_Icc.mp (x.2.1 0); have hx1 := Set.mem_Icc.mp (x.2.1 1)
      have hy0 := Set.mem_Icc.mp (y.2.1 0); have hy1 := Set.mem_Icc.mp (y.2.1 1)
      have hd0 := hxy.2 0; have hd1 := hxy.2 1
      fin_cases i
      · dsimp only [f2]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        split_ifs <;> omega
      · dsimp only [f2]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        split_ifs <;> omega
  let G : digitalSphereSet 1 × Set.Icc (0 : ℤ) 3 → digitalSphereSet 1 := fun p ↦
    if p.2.1 = 0 then p.1
    else if p.2.1 = 1 then f1 p.1
    else if p.2.1 = 2 then f2 (f1 p.1)
    else p₀
  refine ⟨⟨p₀⟩, p₀, isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
    ⟨3, G, fun _ ↦ rfl, fun _ ↦ rfl,
      fun t ↦ digitalContinuous_iff_adjOrEq.mpr fun x y hxy ↦ ?_,
      fun x ↦ digitalContinuous_iff_adjOrEq.mpr fun s t hst ↦ ?_⟩⟩
  · dsimp only [G]; split_ifs with ht0 ht1 ht2
    · exact adjOrEq_iff.mpr (Or.inl hxy)
    · exact hf1_cont.map_adjOrEq (adjOrEq_iff.mpr (Or.inl hxy))
    · exact (hf2_cont.comp hf1_cont).map_adjOrEq (adjOrEq_iff.mpr (Or.inl hxy))
    · exact (digitalSphereGraph 1 2).adjOrEq_refl p₀
  · rw [digitalIntervalGraph_adj_iff_natAbs] at hst
    have hs := Set.mem_Icc.mp s.2; have ht := Set.mem_Icc.mp t.2
    simp only [Nat.cast_ofNat] at hs ht
    have hx0 := Set.mem_Icc.mp (x.2.1 0); have hx1 := Set.mem_Icc.mp (x.2.1 1)
    have h01 : (digitalSphereGraph 1 2).AdjOrEq x (f1 x) := by
      rw [adjOrEq_iff, digitalSphereGraph_adj, digitalGridGraph_self_adj]
      by_cases heq : x = f1 x
      · exact Or.inr heq
      · refine Or.inl ⟨Subtype.coe_ne_coe.mpr heq, fun i ↦ ?_⟩
        fin_cases i
        · dsimp only [f1]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          split_ifs <;> omega
        · dsimp only [f1]
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          omega
    have h12 : (digitalSphereGraph 1 2).AdjOrEq (f1 x) (f2 (f1 x)) := by
      rw [adjOrEq_iff, digitalSphereGraph_adj, digitalGridGraph_self_adj]
      by_cases heq : f1 x = f2 (f1 x)
      · exact Or.inr heq
      · refine Or.inl ⟨Subtype.coe_ne_coe.mpr heq, fun i ↦ ?_⟩
        fin_cases i
        · dsimp only [f2, f1]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          split_ifs <;> omega
        · dsimp only [f2, f1]
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          by_cases hx0m : x.1 0 = -1 <;> by_cases hx1m : x.1 1 = -1 <;>
            simp [hx0m, hx1m]; omega
    have h23 : (digitalSphereGraph 1 2).AdjOrEq (f2 (f1 x)) p₀ := by
      rw [adjOrEq_iff, digitalSphereGraph_adj, digitalGridGraph_self_adj]
      by_cases heq : f2 (f1 x) = p₀
      · exact Or.inr heq
      · refine Or.inl ⟨Subtype.coe_ne_coe.mpr heq, fun i ↦ ?_⟩
        fin_cases i
        · dsimp only [f2, f1, p₀]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          omega
        · dsimp only [f2, f1, p₀]
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            sub_zero]
          split_ifs <;> omega
    dsimp only [G]; split_ifs with hs0 hs1 hs2 ht0 ht1 ht2
    · exact (digitalSphereGraph 1 2).adjOrEq_refl x
    · exact h01
    · omega
    · omega
    · exact (digitalSphereGraph 1 2).adjOrEq_symm h01
    · exact (digitalSphereGraph 1 2).adjOrEq_refl (f1 x)
    · exact h12
    · omega
    · omega
    · exact (digitalSphereGraph 1 2).adjOrEq_symm h12
    · exact (digitalSphereGraph 1 2).adjOrEq_refl (f2 (f1 x))
    · exact h23
    · omega
    · omega
    · exact (digitalSphereGraph 1 2).adjOrEq_symm h23
    · exact (digitalSphereGraph 1 2).adjOrEq_refl p₀

private def cycle8Graph : SimpleGraph (ZMod 8) where
  Adj u v := v - u = 1 ∨ u - v = 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

private def sphereOneToCycle8 (x : digitalSphereSet 1) : ZMod 8 :=
  if x.1 0 = 1 ∧ x.1 1 = 0 then 0
  else if x.1 0 = 1 ∧ x.1 1 = 1 then 1
  else if x.1 0 = 0 ∧ x.1 1 = 1 then 2
  else if x.1 0 = -1 ∧ x.1 1 = 1 then 3
  else if x.1 0 = -1 ∧ x.1 1 = 0 then 4
  else if x.1 0 = -1 ∧ x.1 1 = -1 then 5
  else if x.1 0 = 0 ∧ x.1 1 = -1 then 6
  else 7

private def cycle8ToSphereOne : ZMod 8 → digitalSphereSet 1
  | ⟨0, _⟩ => ⟨![1, 0], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 0; simp at this⟩
  | ⟨1, _⟩ => ⟨![1, 1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 0; simp at this⟩
  | ⟨2, _⟩ => ⟨![0, 1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 1; simp at this⟩
  | ⟨3, _⟩ => ⟨![-1, 1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 1; simp at this⟩
  | ⟨4, _⟩ => ⟨![-1, 0], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 0; simp at this⟩
  | ⟨5, _⟩ => ⟨![-1, -1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 0; simp at this⟩
  | ⟨6, _⟩ => ⟨![0, -1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 1; simp at this⟩
  | ⟨7, _⟩ => ⟨![1, -1], fun i ↦ by fin_cases i <;> decide,
      fun h ↦ by have := congrFun h 1; simp at this⟩

private lemma cycle8ToSphereOne_adj_iff (u v : ZMod 8) :
    (digitalSphereGraph 1 1).Adj (cycle8ToSphereOne u) (cycle8ToSphereOne v) ↔
      cycle8Graph.Adj u v := by
  rw [digitalSphereGraph_adj, digitalGridGraph_adj]
  dsimp only [cycle8Graph]
  fin_cases u <;> fin_cases v <;> decide

private def sphereOneC4IsoCycle8 : digitalSphereGraph 1 1 ≃g cycle8Graph where
  toFun := sphereOneToCycle8
  invFun := cycle8ToSphereOne
  left_inv x := by
    have h0 := Set.mem_Icc.mp (x.2.1 0); have h1 := Set.mem_Icc.mp (x.2.1 1)
    have hne : ¬ (x.1 0 = 0 ∧ x.1 1 = 0) := fun ⟨a0, a1⟩ ↦
      x.2.2 (funext fun i ↦ by fin_cases i <;> assumption)
    ext i; fin_cases i <;> dsimp only [sphereOneToCycle8, cycle8ToSphereOne] <;>
      split_ifs <;> simp <;> omega
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' {x y} := by
    have h := cycle8ToSphereOne_adj_iff (sphereOneToCycle8 x) (sphereOneToCycle8 y)
    have lx : cycle8ToSphereOne (sphereOneToCycle8 x) = x := by
      have h0 := Set.mem_Icc.mp (x.2.1 0); have h1 := Set.mem_Icc.mp (x.2.1 1)
      have hne : ¬ (x.1 0 = 0 ∧ x.1 1 = 0) := fun ⟨a0, a1⟩ ↦
        x.2.2 (funext fun i ↦ by fin_cases i <;> assumption)
      ext i; fin_cases i <;> dsimp only [sphereOneToCycle8, cycle8ToSphereOne] <;>
        split_ifs <;> simp <;> omega
    have ly : cycle8ToSphereOne (sphereOneToCycle8 y) = y := by
      have h0 := Set.mem_Icc.mp (y.2.1 0); have h1 := Set.mem_Icc.mp (y.2.1 1)
      have hne : ¬ (y.1 0 = 0 ∧ y.1 1 = 0) := fun ⟨a0, a1⟩ ↦
        y.2.2 (funext fun i ↦ by fin_cases i <;> assumption)
      ext i; fin_cases i <;> dsimp only [sphereOneToCycle8, cycle8ToSphereOne] <;>
        split_ifs <;> simp <;> omega
    rw [lx, ly] at h
    exact h.symm

private def zmod8SignedStep (d : ZMod 8) : ℤ :=
  if d = 1 then 1 else if d = 7 then -1 else 0

private lemma zmod8SignedStep_eq_of_adjOrEq {d : ZMod 8} (hd : d = 0 ∨ d = 1 ∨ d = 7) :
    ((zmod8SignedStep d : ℤ) : ZMod 8) = d := by
  rcases hd with rfl | rfl | rfl <;> decide

private lemma zmod8SignedStep_abs_le_one (d : ZMod 8) : (zmod8SignedStep d).natAbs ≤ 1 := by
  dsimp [zmod8SignedStep]; split_ifs <;> decide

private def cycle8WindingSum (f : ZMod 8 → ZMod 8) : ℤ :=
  ∑ i : ZMod 8, zmod8SignedStep (f (i + 1) - f i)

private lemma cycle8Graph_adjOrEq_iff {u v : ZMod 8} :
    cycle8Graph.AdjOrEq u v ↔ v - u = 0 ∨ v - u = 1 ∨ v - u = 7 := by
  rw [adjOrEq_iff]; dsimp only [cycle8Graph]
  have hd : ∀ d : ZMod 8, (d = 1 ∨ -d = 1) ∨ d = 0 ↔ d = 0 ∨ d = 1 ∨ d = 7 := by decide
  have h1 : (v - u = 1 ∨ u - v = 1) ∨ u = v ↔
      ((v - u = 1 ∨ -(v - u) = 1) ∨ v - u = 0) := by
    rw [neg_sub, eq_comm (a := u), sub_eq_zero]
  exact h1.trans (hd (v - u))

private lemma cycle8WindingSum_step_invariant {f g : ZMod 8 → ZMod 8}
    (hf : DigitalContinuous cycle8Graph cycle8Graph f)
    (hg : DigitalContinuous cycle8Graph cycle8Graph g)
    (hfg : ∀ i : ZMod 8, cycle8Graph.AdjOrEq (f i) (g i)) :
    cycle8WindingSum f = cycle8WindingSum g := by
  have hcob : ∀ i : ZMod 8,
      zmod8SignedStep (g (i + 1) - g i) - zmod8SignedStep (f (i + 1) - f i) =
      zmod8SignedStep (g (i + 1) - f (i + 1)) - zmod8SignedStep (g i - f i) := by
    intro i
    have h1 := cycle8Graph_adjOrEq_iff.mp (hf.adjOrEq (Or.inl (add_sub_cancel_left i 1)))
    have h2 := cycle8Graph_adjOrEq_iff.mp (hg.adjOrEq (Or.inl (add_sub_cancel_left i 1)))
    have h3 := cycle8Graph_adjOrEq_iff.mp (hfg i)
    have h4 := cycle8Graph_adjOrEq_iff.mp (hfg (i + 1))
    have hc1 := zmod8SignedStep_eq_of_adjOrEq h1
    have hc2 := zmod8SignedStep_eq_of_adjOrEq h2
    have hc3 := zmod8SignedStep_eq_of_adjOrEq h3
    have hc4 := zmod8SignedStep_eq_of_adjOrEq h4
    have b1 := zmod8SignedStep_abs_le_one (f (i + 1) - f i)
    have b2 := zmod8SignedStep_abs_le_one (g (i + 1) - g i)
    have b3 := zmod8SignedStep_abs_le_one (g i - f i)
    have b4 := zmod8SignedStep_abs_le_one (g (i + 1) - f (i + 1))
    have hmod : (((zmod8SignedStep (g (i + 1) - g i) - zmod8SignedStep (f (i + 1) - f i)) -
        (zmod8SignedStep (g (i + 1) - f (i + 1)) - zmod8SignedStep (g i - f i)) : ℤ) : ZMod 8) =
        0 := by
      push_cast; rw [hc1, hc2, hc3, hc4]; ring
    have h8 : (8 : ℤ) ∣ (zmod8SignedStep (g (i + 1) - g i) - zmod8SignedStep (f (i + 1) - f i)) -
        (zmod8SignedStep (g (i + 1) - f (i + 1)) - zmod8SignedStep (g i - f i)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hmod
    obtain ⟨q, hq⟩ := h8
    omega
  have hsum : ∑ i : ZMod 8,
      (zmod8SignedStep (g (i + 1) - g i) - zmod8SignedStep (f (i + 1) - f i)) = 0 := by
    simp_rw [hcob, Finset.sum_sub_distrib]
    have hshift : ∑ i : ZMod 8, zmod8SignedStep (g (i + 1) - f (i + 1)) =
        ∑ i : ZMod 8, zmod8SignedStep (g i - f i) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod 8)) (fun i ↦ zmod8SignedStep (g i - f i))
    omega
  rw [Finset.sum_sub_distrib] at hsum
  exact (sub_eq_zero.mp hsum).symm

/-- The digital $1$-sphere `(digitalSphereGraph 1 1)` with $4$-adjacency is not digitally
$4$-contractible. -/
theorem not_isDigitallyContractible_digitalSphereGraph_one_c4 :
    ¬ IsBoxerContractible (digitalSphereGraph 1 1) := by
  intro hcontr
  have hcontr8 : IsBoxerContractible cycle8Graph := by
    rcases hcontr with ⟨⟨x₀⟩, y₀, hGy₀⟩
    obtain ⟨m, G, hG0, hGm, hGt, hGx⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hGy₀
    let φ := sphereOneC4IsoCycle8
    refine ⟨⟨φ x₀⟩, φ y₀, isBoxerHomotopic_iff_exists_isBoxerHomotopy.mpr
      ⟨m, fun p ↦ φ (G (φ.symm p.1, p.2)),
      fun u ↦ by dsimp only; rw [hG0]; exact φ.apply_symm_apply u,
      fun u ↦ by dsimp only; rw [hGm],
      fun t ↦ (Iso.digitalContinuous φ).comp
        ((hGt t).comp (Iso.digitalContinuous φ.symm)),
      fun u ↦ (Iso.digitalContinuous φ).comp (hGx (φ.symm u))⟩⟩
  rcases hcontr8 with ⟨_, u₀, hGu₀⟩
  obtain ⟨m, G, hG0, hGm, hGt, hGu⟩ := isBoxerHomotopic_iff_exists_isBoxerHomotopy.mp hGu₀
  have hinv : ∀ k : ℕ, (hk : (k : ℤ) ≤ m) →
      cycle8WindingSum (fun u ↦ G (u, ⟨0, Set.left_mem_Icc.mpr (Nat.cast_nonneg m)⟩)) =
      cycle8WindingSum (fun u ↦ G (u, ⟨k, ⟨Nat.cast_nonneg k, hk⟩⟩)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : (k : ℤ) ≤ m := by omega
      rw [ih hk']
      refine cycle8WindingSum_step_invariant
        (hGt ⟨k, ⟨Nat.cast_nonneg k, hk'⟩⟩)
        (hGt ⟨(k + 1 : ℕ), ⟨Nat.cast_nonneg (k + 1), hk⟩⟩)
        (fun u ↦ (hGu u).map_adjOrEq
          (digitalIntervalGraph_adjOrEq_iff_natAbs.mpr (by push_cast; omega)))
  have h0m := hinv m le_rfl
  have hid : (fun u ↦ G (u, ⟨0, Set.left_mem_Icc.mpr (Nat.cast_nonneg m)⟩)) = id := funext hG0
  have hconst : (fun u ↦ G (u, ⟨m, ⟨Nat.cast_nonneg m, le_rfl⟩⟩)) = fun _ ↦ u₀ := funext hGm
  rw [hid, hconst] at h0m
  have hval1 : cycle8WindingSum id = 8 := by decide
  have hval2 : cycle8WindingSum (fun _ ↦ u₀) = 0 := by fin_cases u₀ <;> decide
  omega

/-- The digital $1$-sphere with $4$-adjacency has `2 ≤ TC(S_D^1, 4)` (since it is not
$4$-contractible). -/
theorem two_le_digitalTC_digitalSphereGraph_one_c4 :
    (2 : ℕ∞) ≤ digitalTC (digitalSphereGraph 1 1) := by
  by_contra hlt
  have hle1 : digitalTC (digitalSphereGraph 1 1) ≤ 1 := by
    cases htc : digitalTC (digitalSphereGraph 1 1) with
    | top => rw [htc] at hlt; exact absurd (le_top : (2 : ℕ∞) ≤ ⊤) hlt
    | coe k =>
      rw [htc] at hlt
      have hk : k ≤ 1 := by
        have : ¬ 2 ≤ k := fun h2 ↦ hlt (Nat.cast_le.mpr h2)
        omega
      exact Nat.cast_le.mpr hk
  have hpos : (1 : ℕ∞) ≤ digitalTC (digitalSphereGraph 1 1) := by
    have h1 : digitalCat (digitalSphereGraph 1 1) ≤ digitalTC (digitalSphereGraph 1 1) :=
      digitalCat_le_digitalTC _
    refine le_trans ?_ h1
    refine le_sInf fun n hn ↦ ?_
    rcases hn with ⟨l, rfl, V, huniv, _⟩
    have hl : 0 < l := by
      by_contra hl0; have hlz : l = 0 := Nat.eq_zero_of_not_pos hl0; subst hlz
      let p₀ : digitalSphereSet 1 := ⟨![1, 0], fun i ↦ by
        fin_cases i <;> simp [Set.mem_Icc], fun h ↦ by have := congrFun h 0; simp at this⟩
      have := congrFun (congrArg Membership.mem huniv) p₀; simp at this
    exact Nat.cast_le.mpr hl
  have heq1 : digitalTC (digitalSphereGraph 1 1) = 1 := le_antisymm hle1 hpos
  exact not_isDigitallyContractible_digitalSphereGraph_one_c4
    ((digitalTC_eq_one_iff (digitalSphereGraph 1 1)).mp heq1).2.isBoxerContractible

end CoreTheoremsAndCircle

end DigitalTopology
