module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# Ball-Relation Metric Spaces, Prelength Spaces, and the Metric Completion Monad

This module develops the constructive ball-relation approach to metric spaces and metric
completion due to Richman and O'Connor. Rather than requiring a real-valued distance function
$d : X \times X \to \mathbb{R}$, a ball metric space equips a carrier $X$ with a rational
ball relation $B_\varepsilon(x, y)$ indexed by positive rational radii $\varepsilon > 0$,
expressing that $x$ and $y$ lie within closed distance $\varepsilon$.

On this foundation we formalize prelength spaces (spaces admitting approximate intermediate
points), uniform continuity with an explicit rational modulus $\mu : \mathbb{Q} \to \mathbb{Q}$,
the quotient completion `Metric.BallCompletion` of rational Cauchy approximations, and the
Kleisli monad operations `BallCompletion.pure`, `BallCompletion.bind`, `BallCompletion.map`, and
`BallCompletion.join` on prelength ball metric spaces, together with the monad laws, universal
extension property, completeness of `BallCompletion`, and canonical instances on $\mathbb{Q}$.

## Main declarations

- `Metric.BallMetricSpace`, `Metric.BallMetricSpace.ball_mono`,
  `Metric.BallMetricSpace.ball_of_lt`, `Metric.BallMetricSpace.ball_closed_le`,
  `Metric.BallMetricSpace.ofMetricSpace`, `Metric.instBallMetricSpaceRat`,
  `Metric.ball_rat_iff`: ball-relation metric spaces, radius monotonicity, and canonical
  realization on $\mathbb{Q}$ and classical metric spaces.
- `Metric.PrelengthSpace`, `Metric.PrelengthSpace.exists_midpoint`,
  `Metric.instPrelengthSpaceRat`: prelength spaces with approximate intermediate points and the
  weighted convex-combination witness on $\mathbb{Q}$.
- `Metric.UniformContinuousWith`, `Metric.uniformContinuousWith_iff`,
  `Metric.UniformContinuousWith.id`, `Metric.UniformContinuousWith.comp`,
  `Metric.UniformContinuousWith.const`, `Metric.UniformContinuousWith.mono_modulus`,
  `Metric.UniformContinuousWith₂`, `Metric.uniformContinuousWith₂_iff`,
  `Metric.UniformContinuousWith₂.left`, `Metric.UniformContinuousWith₂.right`: uniform
  continuity with explicit rational moduli.
- `Metric.BallCompletionRaw`, `Metric.BallCompletionRaw.Equiv`, `Metric.BallCompletionRaw.setoid`,
  `Metric.BallCompletionRaw.rawBall`, `Metric.BallCompletion`, `Metric.BallCompletion.mk`,
  `Metric.BallCompletion.ball_mk_iff`, `Metric.instBallMetricSpaceBallCompletion`: Cauchy
  approximations and the quotient metric completion.
- `Metric.BallCompletion.pure`, `Metric.BallCompletion.ball_pure_iff`,
  `Metric.BallCompletion.uniformContinuousWith_pure`, `Metric.BallCompletion.pure_injective`,
  `Metric.BallCompletion.bind`, `Metric.BallCompletion.uniformContinuousWith_bind`,
  `Metric.BallCompletion.bind_pure`, `Metric.BallCompletion.bind_pure_right`,
  `Metric.BallCompletion.bind_assoc`, `Metric.BallCompletion.bind_unique`,
  `Metric.BallCompletion.map`, `Metric.BallCompletion.map₂`,
  `Metric.BallCompletion.map₂_pure_pure`, `Metric.BallCompletion.uniformContinuousWith₂_map₂`,
  `Metric.BallCompletion.map₂_unique`, `Metric.instPrelengthSpaceBallCompletion`,
  `Metric.BallCompletion.join`: the completion monad and its
  universal property on prelength spaces.
- `Metric.CompleteBallMetricSpace`, `Metric.BallCompletion.limit`,
  `Metric.BallCompletion.ball_limit`, `Metric.BallCompletion.pure_limit`,
  `Metric.instCompleteBallMetricSpaceBallCompletion`: completeness of ball metric spaces and
  idempotence of `BallCompletion`.
-/

public section

universe u v w

namespace Metric

/-! ### Ball-Relation Metric Spaces -/

/-- A *ball-relation metric space* equips a type $X$ with a rational ball relation
`ball ε x y` indexed by positive rationals $\varepsilon > 0$, expressing that $x$ and $y$ lie
within closed distance $\varepsilon$, satisfying reflexivity, symmetry, the additive triangle
inequality, closedness under outward rational limits, and point separation. -/
class BallMetricSpace (X : Type u) where
  /-- The rational closed-ball relation $B_\varepsilon(x, y)$. -/
  ball : ℚ → X → X → Prop
  /-- Every point lies in its own $\varepsilon$-ball for $\varepsilon > 0$. -/
  ball_refl : ∀ (x : X) (ε : ℚ), 0 < ε → ball ε x x
  /-- The ball relation is symmetric for $\varepsilon > 0$. -/
  ball_symm : ∀ {x y : X} {ε : ℚ}, 0 < ε → ball ε x y → ball ε y x
  /-- Triangle inequality for positive rational radii. -/
  ball_triangle : ∀ {x y z : X} {ε₁ ε₂ : ℚ}, 0 < ε₁ → 0 < ε₂ →
    ball ε₁ x y → ball ε₂ y z → ball (ε₁ + ε₂) x z
  /-- Closedness of balls under arbitrarily small positive radial enlargements. -/
  ball_closed : ∀ {x y : X} {ε : ℚ}, 0 < ε →
    (∀ δ : ℚ, 0 < δ → ball (ε + δ) x y) → ball ε x y
  /-- Two points lying within every positive rational radius of each other are equal. -/
  ball_eq : ∀ {x y : X}, (∀ ε : ℚ, 0 < ε → ball ε x y) → x = y

namespace BallMetricSpace

variable {X : Type u} [BallMetricSpace X]

/-- Enlarging a positive radius preserves the ball relation. -/
theorem ball_mono {ε₁ ε₂ : ℚ} {x y : X} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (h : ball ε₁ x y) : ball ε₂ x y := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h
  · have hδ : 0 < ε₂ - ε₁ := sub_pos.mpr hlt
    have htri := ball_triangle hε₁ hδ h (ball_refl y (ε₂ - ε₁) hδ)
    rwa [add_sub_cancel] at htri

/-- Strictly enlarging a positive radius preserves the ball relation. -/
theorem ball_of_lt {ε₁ ε₂ : ℚ} {x y : X} (hε₁ : 0 < ε₁) (hlt : ε₁ < ε₂)
    (h : ball ε₁ x y) : ball ε₂ x y :=
  ball_mono hε₁ (le_of_lt hlt) h

/-- Adding a positive rational offset on the right preserves the ball relation. -/
theorem ball_add_right {ε δ : ℚ} {x y : X} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ball ε x y) : ball (ε + δ) x y :=
  ball_of_lt hε (lt_add_of_pos_right ε hδ) h

/-- Adding a positive rational offset on the left preserves the ball relation. -/
theorem ball_add_left {ε δ : ℚ} {x y : X} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ball ε x y) : ball (δ + ε) x y :=
  ball_of_lt hε (lt_add_of_pos_left ε hδ) h

/-- Closedness formulated over all strictly larger rational radii $\varepsilon' > \varepsilon$. -/
theorem ball_closed_le {ε : ℚ} {x y : X} (hε : 0 < ε)
    (h : ∀ ε' : ℚ, ε < ε' → ball ε' x y) : ball ε x y :=
  ball_closed hε fun δ hδ ↦ h (ε + δ) (lt_add_of_pos_right ε hδ)

/-- Two steps of radius $\varepsilon / 2$ compose to a step of radius $\varepsilon$. -/
theorem ball_half {ε : ℚ} {x y z : X} (hε : 0 < ε)
    (hxy : ball (ε / 2) x y) (hyz : ball (ε / 2) y z) : ball ε x z := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have htri := ball_triangle hhalf hhalf hxy hyz
  rwa [add_halves] at htri

/-- Chaining three positive ball steps adds their three radii. -/
theorem ball_three {ε₁ ε₂ ε₃ : ℚ} {x y z w : X}
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃)
    (hxy : ball ε₁ x y) (hyz : ball ε₂ y z) (hzw : ball ε₃ z w) :
    ball (ε₁ + ε₂ + ε₃) x w :=
  ball_triangle (add_pos h₁ h₂) h₃ (ball_triangle h₁ h₂ hxy hyz) hzw

/-- Every classical `MetricSpace` induces a `BallMetricSpace` via `dist x y ≤ ε`. -/
@[instance_reducible]
def ofMetricSpace (Y : Type v) [MetricSpace Y] : BallMetricSpace Y where
  ball ε x y := dist x y ≤ (ε : ℝ)
  ball_refl x ε hε := by
    rw [dist_self]
    exact_mod_cast le_of_lt hε
  ball_symm _ h := by rwa [dist_comm]
  ball_triangle _ _ h₁ h₂ := by
    calc dist _ _ ≤ dist _ _ + dist _ _ := dist_triangle _ _ _
      _ ≤ _ := by exact_mod_cast add_le_add h₁ h₂
  ball_closed _ h := by
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨δ, hδpos, hδlt⟩ := exists_rat_btwn hr
    have hδ : (0 : ℚ) < δ := by exact_mod_cast hδpos
    have hball := h δ hδ
    push_cast at hball
    linarith
  ball_eq h := by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun r hr ↦ ?_)
    obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn hr
    have hε : (0 : ℚ) < ε := by exact_mod_cast hεpos
    have hball := h ε hε
    linarith

end BallMetricSpace

/-- The rational numbers $\mathbb{Q}$ form a `BallMetricSpace` with closed-ball relation
$|x - y| \le \varepsilon$. -/
instance instBallMetricSpaceRat : BallMetricSpace ℚ where
  ball ε x y := |x - y| ≤ ε
  ball_refl x ε hε := by
    rw [sub_self, abs_zero]
    exact le_of_lt hε
  ball_symm _ h := by rwa [abs_sub_comm]
  ball_triangle _ _ h₁ h₂ := by
    calc |(_ : ℚ) - _| ≤ |_ - _| + |_ - _| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h₁ h₂
  ball_closed _ h := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    linarith [h δ hδ]
  ball_eq {x y} h := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    linarith [h ε hε]

/-- Characterization of the ball relation on $\mathbb{Q}$. -/
@[simp, grind =]
theorem ball_rat_iff {ε x y : ℚ} : BallMetricSpace.ball ε x y ↔ |x - y| ≤ ε := Iff.rfl

/-! ### Prelength Spaces -/

/-- A ball-relation metric space $X$ is a *prelength space* if whenever $B_\varepsilon(a, b)$
holds and $\varepsilon < \delta_1 + \delta_2$ for positive rationals
$\varepsilon, \delta_1, \delta_2 > 0$, there exists an intermediate point $c \in X$ with
$B_{\delta_1}(a, c)$ and $B_{\delta_2}(c, b)$. -/
class PrelengthSpace (X : Type u) [BallMetricSpace X] : Prop where
  /-- Existence of approximate intermediate points for strictly split radii. -/
  prelength : ∀ {a b : X} {ε δ₁ δ₂ : ℚ}, 0 < ε → 0 < δ₁ → 0 < δ₂ →
    ε < δ₁ + δ₂ → BallMetricSpace.ball ε a b →
    ∃ c : X, BallMetricSpace.ball δ₁ a c ∧ BallMetricSpace.ball δ₂ c b

/-- Every prelength space admits $\delta$-approximate midpoints for any slack $\delta > 0$. -/
theorem PrelengthSpace.exists_midpoint {X : Type u} [BallMetricSpace X] [PrelengthSpace X]
    {a b : X} {ε δ : ℚ} (hε : 0 < ε) (hδ : 0 < δ) (hab : BallMetricSpace.ball ε a b) :
    ∃ c : X, BallMetricSpace.ball (ε / 2 + δ) a c ∧ BallMetricSpace.ball (ε / 2 + δ) c b := by
  have hmid : 0 < ε / 2 + δ := add_pos (half_pos hε) hδ
  have hlt : ε < (ε / 2 + δ) + (ε / 2 + δ) := by linarith
  exact PrelengthSpace.prelength hε hmid hmid hlt hab

/-- The rational numbers $\mathbb{Q}$ form a prelength space via the weighted convex
combination $c = (\delta_2 a + \delta_1 b) / (\delta_1 + \delta_2)$. -/
instance instPrelengthSpaceRat : PrelengthSpace ℚ where
  prelength {a b ε δ₁ δ₂} _ hδ₁ hδ₂ hlt hab := by
    refine ⟨(δ₂ * a + δ₁ * b) / (δ₁ + δ₂), ?_, ?_⟩
    · rw [ball_rat_iff] at hab ⊢
      have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
      have hdiff : a - (δ₂ * a + δ₁ * b) / (δ₁ + δ₂) = δ₁ * (a - b) / (δ₁ + δ₂) := by
        field_simp [ne_of_gt hden]
        ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos hδ₁, abs_of_pos hden, div_le_iff₀ hden]
      nlinarith
    · rw [ball_rat_iff] at hab ⊢
      have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
      have hdiff : (δ₂ * a + δ₁ * b) / (δ₁ + δ₂) - b = δ₂ * (a - b) / (δ₁ + δ₂) := by
        field_simp [ne_of_gt hden]
        ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos hδ₂, abs_of_pos hden, div_le_iff₀ hden]
      nlinarith

/-! ### Uniform Continuity with Explicit Modulus -/

/-- A function $f : X \to Y$ between ball-relation metric spaces is *uniformly continuous with
modulus* $\mu : \mathbb{Q} \to \mathbb{Q}$ if $\mu(\varepsilon) > 0$ for all $\varepsilon > 0$ and
$B_{\mu(\varepsilon)}(x_1, x_2)$ implies $B_\varepsilon(f(x_1), f(x_2))$. -/
structure UniformContinuousWith {X : Type u} {Y : Type v}
    [BallMetricSpace X] [BallMetricSpace Y] (μ : ℚ → ℚ) (f : X → Y) : Prop where
  /-- The modulus maps positive rationals to positive rationals. -/
  μ_pos : ∀ ε : ℚ, 0 < ε → 0 < μ ε
  /-- Points within radius $\mu(\varepsilon)$ map to points within radius $\varepsilon$. -/
  modulus : ∀ {ε : ℚ} {x₁ x₂ : X}, 0 < ε →
    BallMetricSpace.ball (μ ε) x₁ x₂ → BallMetricSpace.ball ε (f x₁) (f x₂)

/-- Characterization of `UniformContinuousWith`. -/
@[simp, grind =]
theorem uniformContinuousWith_iff {X : Type u} {Y : Type v}
    [BallMetricSpace X] [BallMetricSpace Y] {μ : ℚ → ℚ} {f : X → Y} :
    UniformContinuousWith μ f ↔
      (∀ ε : ℚ, 0 < ε → 0 < μ ε) ∧
      (∀ {ε : ℚ} {x₁ x₂ : X}, 0 < ε →
        BallMetricSpace.ball (μ ε) x₁ x₂ → BallMetricSpace.ball ε (f x₁) (f x₂)) :=
  ⟨fun h ↦ ⟨h.μ_pos, h.modulus⟩, fun ⟨hp, hm⟩ ↦ ⟨hp, hm⟩⟩

namespace UniformContinuousWith

variable {X : Type u} {Y : Type v} {Z : Type w}
  [BallMetricSpace X] [BallMetricSpace Y] [BallMetricSpace Z]

/-- The identity map is uniformly continuous with modulus `id`. -/
theorem id : UniformContinuousWith (_root_.id : ℚ → ℚ) (_root_.id : X → X) where
  μ_pos _ hε := hε
  modulus _ h := h

/-- Composition of uniformly continuous maps composes their moduli in reverse order. -/
theorem comp {μg μf : ℚ → ℚ} {g : Y → Z} {f : X → Y}
    (hg : UniformContinuousWith μg g) (hf : UniformContinuousWith μf f) :
    UniformContinuousWith (fun ε ↦ μf (μg ε)) (g ∘ f) where
  μ_pos ε hε := hf.μ_pos (μg ε) (hg.μ_pos ε hε)
  modulus {ε} _ _ hε h := hg.modulus hε (hf.modulus (hg.μ_pos ε hε) h)

/-- Constant maps are uniformly continuous with modulus `id`. -/
theorem const (y : Y) : UniformContinuousWith (_root_.id : ℚ → ℚ) (fun _ : X ↦ y) where
  μ_pos _ hε := hε
  modulus {ε} _ _ hε _ := BallMetricSpace.ball_refl y ε hε

/-- Shrinking a positive modulus preserves uniform continuity. -/
theorem mono_modulus {μ₁ μ₂ : ℚ → ℚ} {f : X → Y} (hf : UniformContinuousWith μ₁ f)
    (hpos : ∀ ε : ℚ, 0 < ε → 0 < μ₂ ε) (hle : ∀ ε : ℚ, 0 < ε → μ₂ ε ≤ μ₁ ε) :
    UniformContinuousWith μ₂ f where
  μ_pos := hpos
  modulus hε h := hf.modulus hε (BallMetricSpace.ball_mono (hpos _ hε) (hle _ hε) h)

end UniformContinuousWith

/-- A binary map `f : X → Y → Z` between ball-relation metric spaces is *uniformly continuous
with moduli* `μ₁, μ₂ : ℚ → ℚ` if `μ₁ ε, μ₂ ε > 0` for all `ε > 0` and
`ball (μ₁ ε) x₁ x₂` together with `ball (μ₂ ε) y₁ y₂` implies `ball ε (f x₁ y₁) (f x₂ y₂)`. -/
structure UniformContinuousWith₂ {X : Type u} {Y : Type v} {Z : Type w}
    [BallMetricSpace X] [BallMetricSpace Y] [BallMetricSpace Z]
    (μ₁ μ₂ : ℚ → ℚ) (f : X → Y → Z) : Prop where
  /-- The first-coordinate modulus maps positive rationals to positive rationals. -/
  μ₁_pos : ∀ ε : ℚ, 0 < ε → 0 < μ₁ ε
  /-- The second-coordinate modulus maps positive rationals to positive rationals. -/
  μ₂_pos : ∀ ε : ℚ, 0 < ε → 0 < μ₂ ε
  /-- Pairs within radii `(μ₁ ε, μ₂ ε)` map to points within radius `ε`. -/
  modulus : ∀ {ε : ℚ} {x₁ x₂ : X} {y₁ y₂ : Y}, 0 < ε →
    BallMetricSpace.ball (μ₁ ε) x₁ x₂ → BallMetricSpace.ball (μ₂ ε) y₁ y₂ →
    BallMetricSpace.ball ε (f x₁ y₁) (f x₂ y₂)

/-- Characterization of `UniformContinuousWith₂`. -/
@[simp, grind =]
theorem uniformContinuousWith₂_iff {X : Type u} {Y : Type v} {Z : Type w}
    [BallMetricSpace X] [BallMetricSpace Y] [BallMetricSpace Z]
    {μ₁ μ₂ : ℚ → ℚ} {f : X → Y → Z} :
    UniformContinuousWith₂ μ₁ μ₂ f ↔
      (∀ ε : ℚ, 0 < ε → 0 < μ₁ ε) ∧
      (∀ ε : ℚ, 0 < ε → 0 < μ₂ ε) ∧
      (∀ {ε : ℚ} {x₁ x₂ : X} {y₁ y₂ : Y}, 0 < ε →
        BallMetricSpace.ball (μ₁ ε) x₁ x₂ → BallMetricSpace.ball (μ₂ ε) y₁ y₂ →
        BallMetricSpace.ball ε (f x₁ y₁) (f x₂ y₂)) :=
  ⟨fun h ↦ ⟨h.μ₁_pos, h.μ₂_pos, h.modulus⟩, fun ⟨h₁, h₂, hm⟩ ↦ ⟨h₁, h₂, hm⟩⟩

namespace UniformContinuousWith₂

variable {X : Type u} {Y : Type v} {Z : Type w}
  [BallMetricSpace X] [BallMetricSpace Y] [BallMetricSpace Z]

/-- Fixing the second argument of a binary uniformly continuous map yields a unary uniformly
continuous map with modulus `μ₁`. -/
theorem left {μ₁ μ₂ : ℚ → ℚ} {f : X → Y → Z}
    (hf : UniformContinuousWith₂ μ₁ μ₂ f) (y : Y) :
    UniformContinuousWith μ₁ (fun x : X ↦ f x y) where
  μ_pos := hf.μ₁_pos
  modulus hε hx := hf.modulus hε hx (BallMetricSpace.ball_refl y (μ₂ _) (hf.μ₂_pos _ hε))

/-- Fixing the first argument of a binary uniformly continuous map yields a unary uniformly
continuous map with modulus `μ₂`. -/
theorem right {μ₁ μ₂ : ℚ → ℚ} {f : X → Y → Z}
    (hf : UniformContinuousWith₂ μ₁ μ₂ f) (x : X) :
    UniformContinuousWith μ₂ (fun y : Y ↦ f x y) where
  μ_pos := hf.μ₂_pos
  modulus hε hy := hf.modulus hε (BallMetricSpace.ball_refl x (μ₁ _) (hf.μ₁_pos _ hε)) hy

/-- Constructing `UniformContinuousWith₂` from separate coordinate-wise uniform continuity
bounds with moduli `μ₁` and `μ₂`, yielding halved-radius moduli `ε ↦ μ₁ (ε / 2)` and
`ε ↦ μ₂ (ε / 2)`. -/
theorem of_separate {μ₁ μ₂ : ℚ → ℚ} {f : X → Y → Z}
    (hμ₁ : ∀ ε : ℚ, 0 < ε → 0 < μ₁ ε) (hμ₂ : ∀ ε : ℚ, 0 < ε → 0 < μ₂ ε)
    (hf₁ : ∀ y : Y, UniformContinuousWith μ₁ (fun x : X ↦ f x y))
    (hf₂ : ∀ x : X, UniformContinuousWith μ₂ (fun y : Y ↦ f x y)) :
    UniformContinuousWith₂ (fun ε ↦ μ₁ (ε / 2)) (fun ε ↦ μ₂ (ε / 2)) f where
  μ₁_pos ε hε := hμ₁ (ε / 2) (half_pos hε)
  μ₂_pos ε hε := hμ₂ (ε / 2) (half_pos hε)
  modulus {ε x₁ x₂ y₁ y₂} hε hx hy := by
    have hhalf : 0 < ε / 2 := half_pos hε
    exact BallMetricSpace.ball_half hε
      ((hf₁ y₁).modulus hhalf hx) ((hf₂ x₂).modulus hhalf hy)

end UniformContinuousWith₂

/-! ### Cauchy Approximations and the Quotient Metric Completion -/

/-- A *Cauchy approximation* in a ball-relation metric space $X$ is a family
`approx : ℚ → X` satisfying $B_{\varepsilon_1 + \varepsilon_2}(\mathrm{approx}(\varepsilon_1),
\mathrm{approx}(\varepsilon_2))$ for all positive rationals $\varepsilon_1, \varepsilon_2 > 0$. -/
@[ext]
structure BallCompletionRaw (X : Type u) [BallMetricSpace X] where
  /-- The rational approximation at precision $\varepsilon > 0$. -/
  approx : ℚ → X
  /-- Mutual coherence of approximations at positive precisions $\varepsilon_1, \varepsilon_2$. -/
  cauchy : ∀ {ε₁ ε₂ : ℚ}, 0 < ε₁ → 0 < ε₂ →
    BallMetricSpace.ball (ε₁ + ε₂) (approx ε₁) (approx ε₂)

namespace BallCompletionRaw

variable {X : Type u} [BallMetricSpace X]

/-- Two Cauchy approximations represent the same completion point if their approximations at
any positive precisions $\varepsilon_1, \varepsilon_2$ lie within
$\varepsilon_1 + \varepsilon_2$. -/
@[expose] def Equiv (x y : BallCompletionRaw X) : Prop :=
  ∀ {ε₁ ε₂ : ℚ}, 0 < ε₁ → 0 < ε₂ →
    BallMetricSpace.ball (ε₁ + ε₂) (x.approx ε₁) (y.approx ε₂)

/-- Reflexivity of Cauchy approximation equivalence. -/
theorem equiv_refl (x : BallCompletionRaw X) : Equiv x x :=
  fun h₁ h₂ ↦ x.cauchy h₁ h₂

/-- Symmetry of Cauchy approximation equivalence. -/
theorem equiv_symm {x y : BallCompletionRaw X} (h : Equiv x y) : Equiv y x := by
  intro ε₁ ε₂ h₁ h₂
  rw [add_comm]
  exact BallMetricSpace.ball_symm (add_pos h₂ h₁) (h h₂ h₁)

/-- Transitivity of Cauchy approximation equivalence via radial closedness. -/
theorem equiv_trans {x y z : BallCompletionRaw X} (hxy : Equiv x y) (hyz : Equiv y z) :
    Equiv x z := by
  intro ε₁ ε₂ h₁ h₂
  refine BallMetricSpace.ball_closed (add_pos h₁ h₂) fun δ hδ ↦ ?_
  have hη : 0 < δ / 2 := half_pos hδ
  have h1 := hxy h₁ hη
  have h2 := hyz hη h₂
  have htri := BallMetricSpace.ball_triangle (add_pos h₁ hη) (add_pos hη h₂) h1 h2
  have hrad : (ε₁ + δ / 2) + (δ / 2 + ε₂) = (ε₁ + ε₂) + δ := by ring
  rwa [hrad] at htri

/-- Equivalence of Cauchy approximations forms an `Equivalence`. -/
theorem equivalence : Equivalence (Equiv (X := X)) where
  refl := equiv_refl
  symm := equiv_symm
  trans := equiv_trans

variable (X) in
/-- Canonical `Setoid` on `BallCompletionRaw X`. -/
@[expose] def setoid : Setoid (BallCompletionRaw X) where
  r := Equiv
  iseqv := equivalence

/-- Raw ball relation of radius $\varepsilon > 0$ between two Cauchy approximations. -/
def rawBall (ε : ℚ) (a b : BallCompletionRaw X) : Prop :=
  0 < ε ∧ ∀ {δ₁ δ₂ : ℚ}, 0 < δ₁ → 0 < δ₂ →
    BallMetricSpace.ball (ε + δ₁ + δ₂) (a.approx δ₁) (b.approx δ₂)

private theorem rawBall_respects_left {ε : ℚ}
    {a₁ a₂ b : BallCompletionRaw X} (ha : Equiv a₁ a₂) (h : rawBall ε a₁ b) :
    rawBall ε a₂ b := by
  refine ⟨h.1, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
  refine BallMetricSpace.ball_closed (add_pos (add_pos h.1 h₁) h₂) fun η hη ↦ ?_
  have hγ : 0 < η / 2 := half_pos hη
  have h1 := equiv_symm ha h₁ hγ
  have h2 := h.2 hγ h₂
  have htri := BallMetricSpace.ball_triangle (add_pos h₁ hγ)
    (add_pos (add_pos h.1 hγ) h₂) h1 h2
  have hrad : (δ₁ + η / 2) + (ε + η / 2 + δ₂) = (ε + δ₁ + δ₂) + η := by ring
  rwa [hrad] at htri

private theorem rawBall_respects_right {ε : ℚ}
    {a b₁ b₂ : BallCompletionRaw X} (hb : Equiv b₁ b₂) (h : rawBall ε a b₁) :
    rawBall ε a b₂ := by
  refine ⟨h.1, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
  refine BallMetricSpace.ball_closed (add_pos (add_pos h.1 h₁) h₂) fun η hη ↦ ?_
  have hγ : 0 < η / 2 := half_pos hη
  have h1 := h.2 h₁ hγ
  have h2 := hb hγ h₂
  have htri := BallMetricSpace.ball_triangle (add_pos (add_pos h.1 h₁) hγ)
    (add_pos hγ h₂) h1 h2
  have hrad : (ε + δ₁ + η / 2) + (η / 2 + δ₂) = (ε + δ₁ + δ₂) + η := by ring
  rwa [hrad] at htri

/-- Equivalence invariance of `rawBall`. -/
theorem rawBall_iff_of_equiv {ε : ℚ}
    {a₁ a₂ b₁ b₂ : BallCompletionRaw X} (ha : Equiv a₁ a₂) (hb : Equiv b₁ b₂) :
    rawBall ε a₁ b₁ ↔ rawBall ε a₂ b₂ :=
  ⟨fun h ↦ rawBall_respects_right hb (rawBall_respects_left ha h),
   fun h ↦ rawBall_respects_right (equiv_symm hb) (rawBall_respects_left (equiv_symm ha) h)⟩

/-- Constant Cauchy approximation embedding a point $x \in X$. -/
@[expose] def pure (x : X) : BallCompletionRaw X where
  approx _ := x
  cauchy h₁ h₂ := BallMetricSpace.ball_refl x _ (add_pos h₁ h₂)

@[simp]
theorem pure_approx (x : X) (ε : ℚ) : (pure x).approx ε = x := rfl

end BallCompletionRaw

/-- The *metric completion* of a ball-relation metric space $X$, defined as the quotient of
Cauchy approximations `BallCompletionRaw X` modulo equivalence `BallCompletionRaw.Equiv`.
Quotienting ensures that point separation $B_\varepsilon(x, y)$ for all $\varepsilon > 0$
yields propositional equality $x = y$. -/
@[expose] def BallCompletion (X : Type u) [BallMetricSpace X] : Type u :=
  Quotient (BallCompletionRaw.setoid X)

namespace BallCompletion

variable {X : Type u} [BallMetricSpace X]

/-- Construct a completion point from a Cauchy approximation. -/
@[expose] def mk (a : BallCompletionRaw X) : BallCompletion X :=
  Quotient.mk (BallCompletionRaw.setoid X) a

/-- Induction principle for `BallCompletion X`. -/
theorem ind {motive : BallCompletion X → Prop}
    (mk_case : ∀ a : BallCompletionRaw X, motive (mk a)) (x : BallCompletion X) :
    motive x :=
  Quotient.ind mk_case x

/-- Choose a representative Cauchy approximation for a point in `BallCompletion X`. -/
@[expose] noncomputable def out (x : BallCompletion X) : BallCompletionRaw X :=
  Quotient.out x

/-- Choosing a representative and quotienting recovers the original completion point. -/
@[simp]
theorem mk_out (x : BallCompletion X) : mk (out x) = x :=
  Quotient.out_eq x

/-- Equivalent Cauchy approximations determine equal completion points. -/
theorem sound {a b : BallCompletionRaw X} (h : BallCompletionRaw.Equiv a b) :
    mk a = mk b :=
  Quotient.sound h

/-- Equal completion points arise from equivalent Cauchy approximations. -/
theorem exact {a b : BallCompletionRaw X} (h : mk a = mk b) :
    BallCompletionRaw.Equiv a b :=
  Quotient.exact h

/-- Chosen representative of `mk a` is equivalent to `a`. -/
theorem out_equiv (a : BallCompletionRaw X) :
    BallCompletionRaw.Equiv (out (mk a)) a :=
  exact (mk_out (mk a))

/-- `BallCompletion X` inherits a canonical `BallMetricSpace` structure where
$B_\varepsilon([a], [b])$ holds iff $\varepsilon > 0$ and
$B_{\varepsilon + \delta_1 + \delta_2}(a(\delta_1), b(\delta_2))$ for all
$\delta_1, \delta_2 > 0$. -/
instance instBallMetricSpaceBallCompletion : BallMetricSpace (BallCompletion X) where
  ball ε := Quotient.lift₂ (BallCompletionRaw.rawBall ε)
    fun _ _ _ _ (ha : BallCompletionRaw.Equiv _ _) (hb : BallCompletionRaw.Equiv _ _) ↦
      propext (BallCompletionRaw.rawBall_iff_of_equiv ha hb)
  ball_refl x ε hε := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      refine ⟨hε, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
      rw [add_assoc]
      exact BallMetricSpace.ball_add_left (add_pos h₁ h₂) hε (a.cauchy h₁ h₂)
  ball_symm {x y ε} hε h := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      induction y using BallCompletion.ind with
      | mk_case b =>
        refine ⟨hε, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
        have hrad : ε + δ₁ + δ₂ = ε + δ₂ + δ₁ := by ring
        rw [hrad]
        exact BallMetricSpace.ball_symm (add_pos (add_pos hε h₂) h₁) (h.2 h₂ h₁)
  ball_triangle {x y z ε₁ ε₂} hε₁ hε₂ hxy hyz := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      induction y using BallCompletion.ind with
      | mk_case b =>
        induction z using BallCompletion.ind with
        | mk_case c =>
          refine ⟨add_pos hε₁ hε₂, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
          refine BallMetricSpace.ball_closed
            (add_pos (add_pos (add_pos hε₁ hε₂) h₁) h₂) fun η hη ↦ ?_
          have hγ : 0 < η / 2 := half_pos hη
          have h1 := hxy.2 h₁ hγ
          have h2 := hyz.2 hγ h₂
          have htri := BallMetricSpace.ball_triangle
            (add_pos (add_pos hε₁ h₁) hγ) (add_pos (add_pos hε₂ hγ) h₂) h1 h2
          have hrad : (ε₁ + δ₁ + η / 2) + (ε₂ + η / 2 + δ₂) =
            (ε₁ + ε₂ + δ₁ + δ₂) + η := by ring
          rwa [hrad] at htri
  ball_closed {x y ε} hε h := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      induction y using BallCompletion.ind with
      | mk_case b =>
        refine ⟨hε, fun {δ₁ δ₂} h₁ h₂ ↦ ?_⟩
        refine BallMetricSpace.ball_closed (add_pos (add_pos hε h₁) h₂) fun δ hδ ↦ ?_
        have hrad : (ε + δ) + δ₁ + δ₂ = (ε + δ₁ + δ₂) + δ := by ring
        rw [← hrad]
        exact (h δ hδ).2 h₁ h₂
  ball_eq {x y} h := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      induction y using BallCompletion.ind with
      | mk_case b =>
        refine sound fun {δ₁ δ₂} h₁ h₂ ↦ ?_
        refine BallMetricSpace.ball_closed (add_pos h₁ h₂) fun ε hε ↦ ?_
        have hrad : (δ₁ + δ₂) + ε = ε + δ₁ + δ₂ := by ring
        rw [hrad]
        exact (h ε hε).2 h₁ h₂

/-- Characterization of the ball relation on representatives in `BallCompletion X`. -/
@[simp, grind =]
theorem ball_mk_iff {ε : ℚ} (hε : 0 < ε) (a b : BallCompletionRaw X) :
    BallMetricSpace.ball ε (mk a) (mk b) ↔
      ∀ {δ₁ δ₂ : ℚ}, 0 < δ₁ → 0 < δ₂ →
        BallMetricSpace.ball (ε + δ₁ + δ₂) (a.approx δ₁) (b.approx δ₂) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hε, h⟩⟩

/-- Canonical embedding of $X$ into its completion `BallCompletion X`. -/
@[expose] def pure (x : X) : BallCompletion X :=
  mk (BallCompletionRaw.pure x)

/-- Unfolding `pure x` as a quotient class. -/
theorem pure_def (x : X) : pure x = mk (BallCompletionRaw.pure x) := rfl

/-- Characterization of the ball relation between embedded points `pure x` and `pure y`. -/
@[simp, grind =]
theorem ball_pure_iff {ε : ℚ} (hε : 0 < ε) (x y : X) :
    BallMetricSpace.ball ε (pure x) (pure y) ↔ BallMetricSpace.ball ε x y := by
  rw [pure_def, pure_def, ball_mk_iff hε]
  constructor
  · intro h
    refine BallMetricSpace.ball_closed hε fun δ hδ ↦ ?_
    have hhalf : 0 < δ / 2 := half_pos hδ
    have hstep := h hhalf hhalf
    simp only [BallCompletionRaw.pure_approx] at hstep
    have hrad : ε + δ / 2 + δ / 2 = ε + δ := by ring
    rwa [hrad] at hstep
  · intro h δ₁ δ₂ h₁ h₂
    simp only [BallCompletionRaw.pure_approx]
    have hle : ε ≤ ε + δ₁ + δ₂ := by linarith
    exact BallMetricSpace.ball_mono hε hle h

/-- The completion embedding `pure : X → BallCompletion X` is uniformly continuous with
modulus `id`. -/
theorem uniformContinuousWith_pure :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (pure (X := X)) where
  μ_pos _ hε := hε
  modulus hε h := (ball_pure_iff hε _ _).mpr h

/-- The completion embedding `pure : X → BallCompletion X` is injective. -/
theorem pure_injective : Function.Injective (pure (X := X)) := by
  intro x y hxy
  refine BallMetricSpace.ball_eq fun ε hε ↦ ?_
  rw [← ball_pure_iff hε, hxy]
  exact BallMetricSpace.ball_refl _ ε hε

/-! ### The Completion Monad on Prelength Spaces -/

section Monad

variable {Y : Type v} {Z : Type w} [BallMetricSpace Y] [BallMetricSpace Z]

/-- Pointwise approximation function defining Kleisli extension. -/
@[expose] noncomputable def bindRaw (μ : ℚ → ℚ)
    (f : X → BallCompletion Y) (a : BallCompletionRaw X) : ℚ → Y :=
  fun ε ↦ (out (f (a.approx (μ (ε / 2))))).approx (ε / 2)

/-- Congruence and Cauchy property of `bindRaw` on equivalent Cauchy approximations. -/
theorem bindRaw_equiv_of_equiv [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → BallCompletion Y} (hf : UniformContinuousWith μ f)
    {a₁ a₂ : BallCompletionRaw X} (ha : BallCompletionRaw.Equiv a₁ a₂) :
    ∀ {ε₁ ε₂ : ℚ}, 0 < ε₁ → 0 < ε₂ →
      BallMetricSpace.ball (ε₁ + ε₂) (bindRaw μ f a₁ ε₁) (bindRaw μ f a₂ ε₂) := by
  intro ε₁ ε₂ hε₁ hε₂
  refine BallMetricSpace.ball_closed (add_pos hε₁ hε₂) fun δ hδ ↦ ?_
  have hr₁ : 0 < ε₁ / 2 := half_pos hε₁
  have hr₂ : 0 < ε₂ / 2 := half_pos hε₂
  have hη : 0 < δ / 4 := by linarith
  have hμη : 0 < μ (δ / 4) := hf.μ_pos (δ / 4) hη
  have hγ : 0 < μ (δ / 4) / 2 := half_pos hμη
  have hμ₁ : 0 < μ (ε₁ / 2) := hf.μ_pos (ε₁ / 2) hr₁
  have hμ₂ : 0 < μ (ε₂ / 2) := hf.μ_pos (ε₂ / 2) hr₂
  have hstep1 : BallMetricSpace.ball (μ (ε₁ / 2) + μ (δ / 4) / 2)
      (a₁.approx (μ (ε₁ / 2))) (a₂.approx (μ (δ / 4) / 2)) := ha hμ₁ hγ
  have hlt1 : μ (ε₁ / 2) + μ (δ / 4) / 2 < μ (ε₁ / 2) + μ (δ / 4) := by linarith
  obtain ⟨c₁, hc₁a, hc₁b⟩ := PrelengthSpace.prelength
    (add_pos hμ₁ hγ) hμ₁ hμη hlt1 hstep1
  have hstep2 : BallMetricSpace.ball (μ (δ / 4) / 2 + μ (ε₂ / 2))
      (a₂.approx (μ (δ / 4) / 2)) (a₂.approx (μ (ε₂ / 2))) := a₂.cauchy hγ hμ₂
  have hlt2 : μ (δ / 4) / 2 + μ (ε₂ / 2) < μ (δ / 4) + μ (ε₂ / 2) := by linarith
  obtain ⟨c₂, hc₂a, hc₂b⟩ := PrelengthSpace.prelength
    (add_pos hγ hμ₂) hμη hμ₂ hlt2 hstep2
  have hf1 : BallMetricSpace.ball (ε₁ / 2) (f (a₁.approx (μ (ε₁ / 2)))) (f c₁) :=
    hf.modulus hr₁ hc₁a
  have hf2 : BallMetricSpace.ball (δ / 4) (f c₁) (f (a₂.approx (μ (δ / 4) / 2))) :=
    hf.modulus hη hc₁b
  have hf3 : BallMetricSpace.ball (δ / 4) (f (a₂.approx (μ (δ / 4) / 2))) (f c₂) :=
    hf.modulus hη hc₂a
  have hf4 : BallMetricSpace.ball (ε₂ / 2) (f c₂) (f (a₂.approx (μ (ε₂ / 2)))) :=
    hf.modulus hr₂ hc₂b
  have hf12 := BallMetricSpace.ball_triangle hr₁ hη hf1 hf2
  have hf34 := BallMetricSpace.ball_triangle hη hr₂ hf3 hf4
  have hftot := BallMetricSpace.ball_triangle (add_pos hr₁ hη) (add_pos hη hr₂) hf12 hf34
  rw [← mk_out (f (a₁.approx (μ (ε₁ / 2)))), ← mk_out (f (a₂.approx (μ (ε₂ / 2)))),
    ball_mk_iff (add_pos (add_pos hr₁ hη) (add_pos hη hr₂))] at hftot
  have heval := hftot hr₁ hr₂
  have hle : ((ε₁ / 2 + δ / 4) + (δ / 4 + ε₂ / 2)) + ε₁ / 2 + ε₂ / 2 ≤
      (ε₁ + ε₂) + δ := by linarith
  exact BallMetricSpace.ball_mono
    (add_pos (add_pos (add_pos (add_pos hr₁ hη) (add_pos hη hr₂)) hr₁) hr₂) hle heval

/-- Cauchy approximation lifting `a : BallCompletionRaw X` along `f : X → BallCompletion Y`. -/
@[expose] noncomputable def bindApprox [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → BallCompletion Y} (hf : UniformContinuousWith μ f)
    (a : BallCompletionRaw X) : BallCompletionRaw Y where
  approx := bindRaw μ f a
  cauchy h₁ h₂ := bindRaw_equiv_of_equiv hf (BallCompletionRaw.equiv_refl a) h₁ h₂

/-- Kleisli extension `BallCompletion.bind` lifting a uniformly continuous map
$f : X \to \mathcal{C} Y$ (with modulus $\mu$) on a prelength space $X$ to a map
$\mathcal{C} X \to \mathcal{C} Y$ defined on representatives by
$(\mathrm{bind}(f)(a))(\varepsilon) = f(a(\mu(\varepsilon / 2)))(\varepsilon / 2)$. -/
@[expose] noncomputable def bind [PrelengthSpace X] {μ : ℚ → ℚ}
    (f : X → BallCompletion Y) (hf : UniformContinuousWith μ f) :
    BallCompletion X → BallCompletion Y :=
  Quotient.lift (fun a ↦ mk (bindApprox hf a))
    fun _ _ ha ↦ sound (bindRaw_equiv_of_equiv hf ha)

/-- Evaluation of `bind` on a representative Cauchy approximation. -/
theorem bind_mk [PrelengthSpace X] {μ : ℚ → ℚ}
    (f : X → BallCompletion Y) (hf : UniformContinuousWith μ f)
    (a : BallCompletionRaw X) :
    bind f hf (mk a) = mk (bindApprox hf a) := rfl

/-- Left monad identity: `bind f hf (pure a) = f a`. -/
@[simp]
theorem bind_pure [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → BallCompletion Y} (hf : UniformContinuousWith μ f) (a : X) :
    bind f hf (pure a) = f a := by
  rw [pure_def, bind_mk, ← mk_out (f a)]
  refine sound fun {ε₁ ε₂} h₁ h₂ ↦ ?_
  have hr₁ : 0 < ε₁ / 2 := half_pos h₁
  have hcauchy := (out (f a)).cauchy hr₁ h₂
  have hle : ε₁ / 2 + ε₂ ≤ ε₁ + ε₂ := by linarith
  exact BallMetricSpace.ball_mono (add_pos hr₁ h₂) hle hcauchy

/-- Right monad identity: `bind pure uniformContinuousWith_pure x = x`. -/
@[simp]
theorem bind_pure_right [PrelengthSpace X] (x : BallCompletion X) :
    bind pure uniformContinuousWith_pure x = x := by
  induction x using BallCompletion.ind with
  | mk_case a =>
    rw [bind_mk]
    refine sound fun {ε₁ ε₂} h₁ h₂ ↦ ?_
    refine BallMetricSpace.ball_closed (add_pos h₁ h₂) fun δ hδ ↦ ?_
    have hr₁ : 0 < ε₁ / 2 := half_pos h₁
    have hout := out_equiv (BallCompletionRaw.pure (a.approx (ε₁ / 2))) hr₁ hδ
    simp only [BallCompletionRaw.pure_approx] at hout
    have hcauchy := a.cauchy hr₁ h₂
    have htri := BallMetricSpace.ball_triangle (add_pos hr₁ hδ) (add_pos hr₁ h₂) hout hcauchy
    have hrad : (ε₁ / 2 + δ) + (ε₁ / 2 + ε₂) = (ε₁ + ε₂) + δ := by ring
    rwa [hrad] at htri

/-- Lifting `f : X → BallCompletion Y` via `bind` is uniformly continuous with modulus
$\varepsilon \mapsto \mu(\varepsilon / 2)$. -/
theorem uniformContinuousWith_bind [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → BallCompletion Y} (hf : UniformContinuousWith μ f) :
    UniformContinuousWith (fun ε ↦ μ (ε / 2)) (bind f hf) where
  μ_pos ε hε := hf.μ_pos (ε / 2) (half_pos hε)
  modulus {ε x₁ x₂} hε h := by
    induction x₁ using BallCompletion.ind with
    | mk_case a₁ =>
      induction x₂ using BallCompletion.ind with
      | mk_case a₂ =>
        have hhalf : 0 < ε / 2 := half_pos hε
        have hμhalf : 0 < μ (ε / 2) := hf.μ_pos (ε / 2) hhalf
        rw [ball_mk_iff hμhalf] at h
        rw [bind_mk, bind_mk, ball_mk_iff hε]
        intro δ₁ δ₂ h₁ h₂
        refine BallMetricSpace.ball_closed (add_pos (add_pos hε h₁) h₂) fun γ hγ ↦ ?_
        have hr₁ : 0 < δ₁ / 2 := half_pos h₁
        have hr₂ : 0 < δ₂ / 2 := half_pos h₂
        have hη : 0 < γ / 2 := half_pos hγ
        have hμ₁ : 0 < μ (δ₁ / 2) := hf.μ_pos (δ₁ / 2) hr₁
        have hμ₂ : 0 < μ (δ₂ / 2) := hf.μ_pos (δ₂ / 2) hr₂
        have hμη : 0 < μ (γ / 2) := hf.μ_pos (γ / 2) hη
        have hs : 0 < μ (γ / 2) / 3 := by linarith
        have ha := h hμ₁ hμ₂
        have hlt1 : μ (ε / 2) + μ (δ₁ / 2) + μ (δ₂ / 2) <
            μ (δ₁ / 2) + (μ (ε / 2) + μ (δ₂ / 2) + μ (γ / 2) / 3) := by linarith
        obtain ⟨c₁, hc₁a, hc₁b⟩ := PrelengthSpace.prelength
          (add_pos (add_pos hμhalf hμ₁) hμ₂) hμ₁
          (add_pos (add_pos hμhalf hμ₂) hs) hlt1 ha
        have hlt2 : μ (ε / 2) + μ (δ₂ / 2) + μ (γ / 2) / 3 <
            μ (ε / 2) + (μ (δ₂ / 2) + 2 * (μ (γ / 2) / 3)) := by linarith
        obtain ⟨c₂, hc₂a, hc₂b⟩ := PrelengthSpace.prelength
          (add_pos (add_pos hμhalf hμ₂) hs) hμhalf
          (add_pos hμ₂ (mul_pos (by norm_num) hs)) hlt2 hc₁b
        have hlt3 : μ (δ₂ / 2) + 2 * (μ (γ / 2) / 3) <
            μ (γ / 2) + μ (δ₂ / 2) := by linarith
        obtain ⟨c₃, hc₃a, hc₃b⟩ := PrelengthSpace.prelength
          (add_pos hμ₂ (mul_pos (by norm_num) hs)) hμη hμ₂ hlt3 hc₂b
        have hf1 := hf.modulus hr₁ hc₁a
        have hf2 := hf.modulus hhalf hc₂a
        have hf3 := hf.modulus hη hc₃a
        have hf4 := hf.modulus hr₂ hc₃b
        have hftot := BallMetricSpace.ball_three (add_pos hr₁ hhalf) hη hr₂
          (BallMetricSpace.ball_triangle hr₁ hhalf hf1 hf2) hf3 hf4
        rw [← mk_out (f (a₁.approx (μ (δ₁ / 2)))), ← mk_out (f (a₂.approx (μ (δ₂ / 2)))),
          ball_mk_iff (add_pos (add_pos (add_pos hr₁ hhalf) hη) hr₂)] at hftot
        have heval := hftot hr₁ hr₂
        have hle : (((δ₁ / 2 + ε / 2) + γ / 2 + δ₂ / 2) + δ₁ / 2 + δ₂ / 2) ≤
            (ε + δ₁ + δ₂) + γ := by linarith
        exact BallMetricSpace.ball_mono
          (add_pos (add_pos (add_pos (add_pos (add_pos hr₁ hhalf) hη) hr₂) hr₁) hr₂) hle heval

/-- Associativity of the completion monad `BallCompletion.bind` on prelength spaces. -/
theorem bind_assoc [PrelengthSpace X] [PrelengthSpace Y]
    {μg μf : ℚ → ℚ} {g : X → BallCompletion Y} {f : Y → BallCompletion Z}
    (hg : UniformContinuousWith μg g) (hf : UniformContinuousWith μf f)
    (x : BallCompletion X) :
    bind f hf (bind g hg x) =
      bind (fun a ↦ bind f hf (g a)) ((uniformContinuousWith_bind hf).comp hg) x := by
  induction x using BallCompletion.ind with
  | mk_case a =>
    refine BallMetricSpace.ball_eq fun ε hε ↦ ?_
    have hε0 : 0 < ε / 4 := by linarith
    rw [bind_mk, bind_mk, bind_mk, ball_mk_iff hε]
    intro δ₁ δ₂ h₁ h₂
    have hr₁ : 0 < δ₁ / 2 := half_pos h₁
    have hr₂ : 0 < δ₂ / 2 := half_pos h₂
    have hr₂' : 0 < δ₂ / 2 / 2 := half_pos hr₂
    have hμf₁ : 0 < μf (δ₁ / 2) := hf.μ_pos (δ₁ / 2) hr₁
    have hμf₂ : 0 < μf (δ₂ / 2 / 2) := hf.μ_pos (δ₂ / 2 / 2) hr₂'
    have hμf₀ : 0 < μf (ε / 4) := hf.μ_pos (ε / 4) hε0
    have hrL : 0 < μf (δ₁ / 2) / 2 := half_pos hμf₁
    have hrR : 0 < μf (ε / 4) / 2 := half_pos hμf₀
    have hμgL : 0 < μg (μf (δ₁ / 2) / 2) := hg.μ_pos _ hrL
    have hμgR : 0 < μg (μf (δ₂ / 2 / 2)) := hg.μ_pos _ hμf₂
    have hη : 0 < μf (ε / 4) / 8 := by linarith
    have hμgη : 0 < μg (μf (ε / 4) / 8) := hg.μ_pos _ hη
    have hγ : 0 < μg (μf (ε / 4) / 8) / 2 := half_pos hμgη
    set uL := a.approx (μg (μf (δ₁ / 2) / 2))
    set uR := a.approx (μg (μf (δ₂ / 2 / 2)))
    have hxa1 : μg (μf (δ₁ / 2) / 2) + μg (μf (ε / 4) / 8) / 2 <
        μg (μf (δ₁ / 2) / 2) + μg (μf (ε / 4) / 8) := by linarith
    obtain ⟨c₁, hc₁a, hc₁b⟩ := PrelengthSpace.prelength
      (add_pos hμgL hγ) hμgL hμgη hxa1 (a.cauchy hμgL hγ)
    have hxa2 : μg (μf (ε / 4) / 8) / 2 + μg (μf (δ₂ / 2 / 2)) <
        μg (μf (ε / 4) / 8) + μg (μf (δ₂ / 2 / 2)) := by linarith
    obtain ⟨c₂, hc₂a, hc₂b⟩ := PrelengthSpace.prelength
      (add_pos hγ hμgR) hμgη hμgR hxa2 (a.cauchy hγ hμgR)
    have hg1 := hg.modulus hrL hc₁a
    have hg2 := hg.modulus hη hc₁b
    have hg3 := hg.modulus hη hc₂a
    have hg4 := hg.modulus hμf₂ hc₂b
    have hgtot := BallMetricSpace.ball_triangle (add_pos hrL hη) (add_pos hη hμf₂)
      (BallMetricSpace.ball_triangle hrL hη hg1 hg2)
      (BallMetricSpace.ball_triangle hη hμf₂ hg3 hg4)
    rw [← mk_out (g uL), ← mk_out (g uR),
      ball_mk_iff (add_pos (add_pos hrL hη) (add_pos hη hμf₂))] at hgtot
    set yL := (out (g uL)).approx (μf (δ₁ / 2) / 2)
    set yR := (out (g uR)).approx (μf (ε / 4) / 2)
    have hy := hgtot hrL hrR
    have hylt1 : ((μf (δ₁ / 2) / 2 + μf (ε / 4) / 8) + (μf (ε / 4) / 8 + μf (δ₂ / 2 / 2))) +
        μf (δ₁ / 2) / 2 + μf (ε / 4) / 2 <
        μf (δ₁ / 2) + (μf (δ₂ / 2 / 2) + 7 * μf (ε / 4) / 8) := by linarith
    obtain ⟨z₁, hz₁a, hz₁b⟩ := PrelengthSpace.prelength
      (add_pos (add_pos (add_pos (add_pos hrL hη) (add_pos hη hμf₂)) hrL) hrR)
      hμf₁ (add_pos hμf₂ (by linarith)) hylt1 hy
    have hylt2 : μf (δ₂ / 2 / 2) + 7 * μf (ε / 4) / 8 <
        μf (δ₂ / 2 / 2) + μf (ε / 4) := by linarith
    obtain ⟨z₂, hz₂a, hz₂b⟩ := PrelengthSpace.prelength
      (add_pos hμf₂ (by linarith)) hμf₂ hμf₀ hylt2 hz₁b
    have hf1 := hf.modulus hr₁ hz₁a
    have hf2 := hf.modulus hr₂' hz₂a
    have hf3 := hf.modulus hε0 hz₂b
    have hpureR : BallMetricSpace.ball (μf (ε / 4)) (pure yR) (g uR) := by
      rw [pure_def, ← mk_out (g uR), ball_mk_iff hμf₀]
      intro s₁ s₂ hs₁ hs₂
      simp only [BallCompletionRaw.pure_approx]
      have hrc := (out (g uR)).cauchy hrR hs₂
      have hle : μf (ε / 4) / 2 + s₂ ≤ μf (ε / 4) + s₁ + s₂ := by linarith
      exact BallMetricSpace.ball_mono (add_pos hrR hs₂) hle hrc
    have hbindR : BallMetricSpace.ball (ε / 2) (f yR) (bind f hf (g uR)) := by
      rw [← bind_pure hf yR]
      have hε4 : ε / 2 / 2 = ε / 4 := by ring
      rw [← hε4] at hpureR
      exact (uniformContinuousWith_bind hf).modulus (half_pos hε) hpureR
    have hchain := BallMetricSpace.ball_three (add_pos hr₁ hr₂') hε0 (half_pos hε)
      (BallMetricSpace.ball_triangle hr₁ hr₂' hf1 hf2) hf3 hbindR
    rw [← mk_out (f yL), ← mk_out (bind f hf (g uR)),
      ball_mk_iff (add_pos (add_pos (add_pos hr₁ hr₂') hε0) (half_pos hε))] at hchain
    have heval := hchain hr₁ hr₂
    dsimp only [bindApprox, bindRaw]
    have hle : (((δ₁ / 2 + δ₂ / 2 / 2) + ε / 4) + ε / 2) + δ₁ / 2 + δ₂ / 2 ≤
        ε + δ₁ + δ₂ := by linarith
    exact BallMetricSpace.ball_mono
      (add_pos (add_pos (add_pos (add_pos (add_pos hr₁ hr₂') hε0) (half_pos hε)) hr₁) hr₂)
      hle heval

/-- Universal property of `BallCompletion.bind`: any uniformly continuous map out of
`BallCompletion X` agreeing with `f` on `pure` coincides with `bind f hf`. -/
theorem bind_unique [PrelengthSpace X] {μ μh : ℚ → ℚ}
    {f : X → BallCompletion Y} (hf : UniformContinuousWith μ f)
    {h : BallCompletion X → BallCompletion Y} (hh : UniformContinuousWith μh h)
    (hpure : ∀ a : X, h (pure a) = f a) (x : BallCompletion X) :
    h x = bind f hf x := by
  induction x using BallCompletion.ind with
  | mk_case a =>
    refine BallMetricSpace.ball_eq fun ε hε ↦ ?_
    have hhalf : 0 < ε / 2 := half_pos hε
    have hμh : 0 < μh (ε / 2) := hh.μ_pos (ε / 2) hhalf
    have hμf : 0 < μ (ε / 4) := hf.μ_pos (ε / 4) (by linarith)
    set δ := min (μh (ε / 2)) (μ (ε / 4))
    have hδ : 0 < δ := lt_min hμh hμf
    have hclose1 : BallMetricSpace.ball (μh (ε / 2)) (mk a) (pure (a.approx δ)) := by
      rw [pure_def, ball_mk_iff hμh]
      intro s₁ s₂ hs₁ hs₂
      simp only [BallCompletionRaw.pure_approx]
      have hle : s₁ + δ ≤ μh (ε / 2) + s₁ + s₂ := by
        have := min_le_left (μh (ε / 2)) (μ (ε / 4))
        linarith
      exact BallMetricSpace.ball_mono (add_pos hs₁ hδ) hle (a.cauchy hs₁ hδ)
    have hclose2 : BallMetricSpace.ball (μ (ε / 4)) (pure (a.approx δ)) (mk a) := by
      rw [pure_def, ball_mk_iff hμf]
      intro s₁ s₂ hs₁ hs₂
      simp only [BallCompletionRaw.pure_approx]
      have hle : δ + s₂ ≤ μ (ε / 4) + s₁ + s₂ := by
        have := min_le_right (μh (ε / 2)) (μ (ε / 4))
        linarith
      exact BallMetricSpace.ball_mono (add_pos hδ hs₂) hle (a.cauchy hδ hs₂)
    have hb1 : BallMetricSpace.ball (ε / 2) (h (mk a)) (f (a.approx δ)) := by
      rw [← hpure (a.approx δ)]
      exact hh.modulus hhalf hclose1
    have hb2 : BallMetricSpace.ball (ε / 2) (f (a.approx δ)) (bind f hf (mk a)) := by
      rw [← bind_pure hf (a.approx δ)]
      have hε4 : ε / 2 / 2 = ε / 4 := by ring
      rw [← hε4] at hclose2
      exact (uniformContinuousWith_bind hf).modulus hhalf hclose2
    exact BallMetricSpace.ball_half hε hb1 hb2

/-- Extensionally equal uniformly continuous functions induce equal `bind` maps. -/
theorem bind_congr [PrelengthSpace X] {μ₁ μ₂ : ℚ → ℚ}
    {f₁ f₂ : X → BallCompletion Y}
    (hf₁ : UniformContinuousWith μ₁ f₁) (hf₂ : UniformContinuousWith μ₂ f₂)
    (heq : ∀ a : X, f₁ a = f₂ a) (x : BallCompletion X) :
    bind f₁ hf₁ x = bind f₂ hf₂ x :=
  bind_unique hf₂ (uniformContinuousWith_bind hf₁)
    (fun a ↦ by rw [bind_pure, heq]) x

/-- Functorial action `BallCompletion.map` lifting a uniformly continuous map $f : X \to Y$
on a prelength space $X$ to $\mathcal{C} X \to \mathcal{C} Y$. -/
@[expose] noncomputable def map [PrelengthSpace X] {μ : ℚ → ℚ}
    (f : X → Y) (hf : UniformContinuousWith μ f) :
    BallCompletion X → BallCompletion Y :=
  bind (pure ∘ f) (uniformContinuousWith_pure.comp hf)

/-- Unfolding `map` in terms of `bind` and `pure`. -/
theorem map_def [PrelengthSpace X] {μ : ℚ → ℚ}
    (f : X → Y) (hf : UniformContinuousWith μ f) :
    map f hf = bind (pure ∘ f) (uniformContinuousWith_pure.comp hf) := rfl

/-- `BallCompletion.map` is uniformly continuous with modulus
$\varepsilon \mapsto \mu(\varepsilon / 2)$. -/
theorem uniformContinuousWith_map [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → Y} (hf : UniformContinuousWith μ f) :
    UniformContinuousWith (fun ε ↦ μ (ε / 2)) (map f hf) :=
  uniformContinuousWith_bind (uniformContinuousWith_pure.comp hf)

/-- Naturality of `pure` with respect to `map`. -/
@[simp]
theorem map_pure [PrelengthSpace X] {μ : ℚ → ℚ}
    {f : X → Y} (hf : UniformContinuousWith μ f) (a : X) :
    map f hf (pure a) = pure (f a) :=
  bind_pure (uniformContinuousWith_pure.comp hf) a

/-- Functoriality on the identity map. -/
@[simp]
theorem map_id [PrelengthSpace X] (x : BallCompletion X) :
    map _root_.id UniformContinuousWith.id x = x :=
  bind_pure_right x

/-- Functoriality on compositions of uniformly continuous maps. -/
theorem map_comp [PrelengthSpace X] [PrelengthSpace Y] {μg μf : ℚ → ℚ}
    {g : Y → Z} {f : X → Y}
    (hg : UniformContinuousWith μg g) (hf : UniformContinuousWith μf f)
    (x : BallCompletion X) :
    map g hg (map f hf x) =
      map (g ∘ f) (hg.comp hf) x := by
  rw [map_def, map_def, bind_assoc]
  exact bind_congr _ _ (fun a ↦ bind_pure (uniformContinuousWith_pure.comp hg) (f a)) x

/-- For any binary uniformly continuous map `f : X → Y → Z` and fixed `y : BallCompletion Y`,
the first-argument section `a ↦ map (f a) (hf.right a) y` is uniformly continuous with modulus
`μ₁`. -/
theorem uniformContinuousWith_map_left [PrelengthSpace Y]
    {μ₁ μ₂ : ℚ → ℚ} {f : X → Y → Z}
    (hf : UniformContinuousWith₂ μ₁ μ₂ f) (y : BallCompletion Y) :
    UniformContinuousWith μ₁
      (fun a : X ↦ map (f a) (hf.right a) y) where
  μ_pos := hf.μ₁_pos
  modulus {ε x₁ x₂} hε hx := by
    induction y using BallCompletion.ind with
    | mk_case b =>
      rw [map_def, map_def, bind_mk, bind_mk, ball_mk_iff hε]
      intro δ₁ δ₂ h₁ h₂
      refine BallMetricSpace.ball_closed (add_pos (add_pos hε h₁) h₂) fun η hη ↦ ?_
      have hr₁ : 0 < δ₁ / 2 := half_pos h₁
      have hr₂ : 0 < δ₂ / 2 := half_pos h₂
      have hη4 : 0 < η / 4 := by linarith
      have hμ₁ : 0 < μ₂ (δ₁ / 2) := hf.μ₂_pos (δ₁ / 2) hr₁
      have hμ₂ : 0 < μ₂ (δ₂ / 2) := hf.μ₂_pos (δ₂ / 2) hr₂
      have hμη : 0 < μ₂ (η / 4) := hf.μ₂_pos (η / 4) hη4
      have hγ : 0 < μ₂ (η / 4) / 2 := half_pos hμη
      have hlt1 : μ₂ (δ₁ / 2) + μ₂ (η / 4) / 2 < μ₂ (δ₁ / 2) + μ₂ (η / 4) := by linarith
      obtain ⟨c₁, hc₁a, hc₁b⟩ := PrelengthSpace.prelength
        (add_pos hμ₁ hγ) hμ₁ hμη hlt1 (b.cauchy hμ₁ hγ)
      have hlt2 : μ₂ (η / 4) / 2 + μ₂ (δ₂ / 2) < μ₂ (η / 4) + μ₂ (δ₂ / 2) := by linarith
      obtain ⟨c₂, hc₂a, hc₂b⟩ := PrelengthSpace.prelength
        (add_pos hγ hμ₂) hμη hμ₂ hlt2 (b.cauchy hγ hμ₂)
      have hout1 : BallMetricSpace.ball (δ₁ / 2 + η / 4)
          ((out (pure (f x₁ (b.approx (μ₂ (δ₁ / 2)))))).approx (δ₁ / 2))
          (f x₁ (b.approx (μ₂ (δ₁ / 2)))) := by
        have ho := out_equiv (BallCompletionRaw.pure (f x₁ (b.approx (μ₂ (δ₁ / 2))))) hr₁ hη4
        rw [← pure_def] at ho
        simpa only [BallCompletionRaw.pure_approx] using ho
      have hout2 : BallMetricSpace.ball (δ₂ / 2 + η / 4)
          (f x₂ (b.approx (μ₂ (δ₂ / 2))))
          ((out (pure (f x₂ (b.approx (μ₂ (δ₂ / 2)))))).approx (δ₂ / 2)) := by
        have ho := out_equiv (BallCompletionRaw.pure (f x₂ (b.approx (μ₂ (δ₂ / 2))))) hr₂ hη4
        rw [← pure_def] at ho
        have hsym := BallMetricSpace.ball_symm (add_pos hr₂ hη4) ho
        simpa only [BallCompletionRaw.pure_approx] using hsym
      have hf1 : BallMetricSpace.ball (δ₁ / 2) (f x₁ (b.approx (μ₂ (δ₁ / 2)))) (f x₁ c₁) :=
        (hf.right x₁).modulus hr₁ hc₁a
      have hf2 : BallMetricSpace.ball (η / 4) (f x₁ c₁) (f x₁ (b.approx (μ₂ (η / 4) / 2))) :=
        (hf.right x₁).modulus hη4 hc₁b
      have hf3 : BallMetricSpace.ball (η / 4) (f x₁ (b.approx (μ₂ (η / 4) / 2))) (f x₁ c₂) :=
        (hf.right x₁).modulus hη4 hc₂a
      have hf4 : BallMetricSpace.ball ε (f x₁ c₂) (f x₂ c₂) :=
        (hf.left c₂).modulus hε hx
      have hf5 : BallMetricSpace.ball (δ₂ / 2) (f x₂ c₂) (f x₂ (b.approx (μ₂ (δ₂ / 2)))) :=
        (hf.right x₂).modulus hr₂ hc₂b
      have hleft : BallMetricSpace.ball ((δ₁ / 2 + η / 4) + δ₁ / 2 + η / 4)
          ((out (pure (f x₁ (b.approx (μ₂ (δ₁ / 2)))))).approx (δ₁ / 2))
          (f x₁ (b.approx (μ₂ (η / 4) / 2))) :=
        BallMetricSpace.ball_three (add_pos hr₁ hη4) hr₁ hη4 hout1 hf1 hf2
      have hright : BallMetricSpace.ball (η / 4 + ε + δ₂ / 2)
          (f x₁ (b.approx (μ₂ (η / 4) / 2))) (f x₂ (b.approx (μ₂ (δ₂ / 2)))) :=
        BallMetricSpace.ball_three hη4 hε hr₂ hf3 hf4 hf5
      have htot := BallMetricSpace.ball_three
        (add_pos (add_pos (add_pos hr₁ hη4) hr₁) hη4)
        (add_pos (add_pos hη4 hε) hr₂) (add_pos hr₂ hη4) hleft hright hout2
      have hrad : ((δ₁ / 2 + η / 4) + δ₁ / 2 + η / 4) +
          (η / 4 + ε + δ₂ / 2) + (δ₂ / 2 + η / 4) = (ε + δ₁ + δ₂) + η := by ring
      simpa only [bindApprox, bindRaw, Function.comp_apply, id_eq, hrad] using htot

/-- Binary functorial lifting `BallCompletion.map₂` lifting a binary uniformly continuous map
`f : X → Y → Z` on prelength spaces `X` and `Y` to `BallCompletion X → BallCompletion Y →
BallCompletion Z`. -/
@[expose] noncomputable def map₂ [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    (f : X → Y → Z) (hf : UniformContinuousWith₂ μ₁ μ₂ f)
    (x : BallCompletion X) (y : BallCompletion Y) : BallCompletion Z :=
  bind (fun a ↦ map (f a) (hf.right a) y) (uniformContinuousWith_map_left hf y) x

/-- Unfolding `map₂` in terms of `bind` and `map`. -/
theorem map₂_def [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    (f : X → Y → Z) (hf : UniformContinuousWith₂ μ₁ μ₂ f)
    (x : BallCompletion X) (y : BallCompletion Y) :
    map₂ f hf x y =
      bind (fun a ↦ map (f a) (hf.right a) y) (uniformContinuousWith_map_left hf y) x :=
  rfl

/-- Evaluating `map₂` on `pure a` in the first coordinate recovers `map (f a)`. -/
@[simp]
theorem map₂_pure_left [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) (a : X) (y : BallCompletion Y) :
    map₂ f hf (pure a) y = map (f a) (hf.right a) y :=
  bind_pure (uniformContinuousWith_map_left hf y) a

/-- Evaluating `map₂` on `pure b` in the second coordinate recovers `map (f · b)`. -/
@[simp]
theorem map₂_pure_right [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) (x : BallCompletion X) (b : Y) :
    map₂ f hf x (pure b) = map (fun a ↦ f a b) (hf.left b) x := by
  rw [map₂_def, map_def]
  exact bind_congr _ _ (fun a ↦ map_pure (hf.right a) b) x

/-- Naturality of `pure` with respect to `map₂`. -/
theorem map₂_pure_pure [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) (a : X) (b : Y) :
    map₂ f hf (pure a) (pure b) = pure (f a b) := by
  rw [map₂_pure_left, map_pure]

/-- Fixing the second completion argument of `map₂ f hf` yields a uniformly continuous map with
modulus `ε ↦ μ₁ (ε / 2)`. -/
theorem uniformContinuousWith_map₂_left [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) (y : BallCompletion Y) :
    UniformContinuousWith (fun ε ↦ μ₁ (ε / 2)) (fun x : BallCompletion X ↦ map₂ f hf x y) :=
  uniformContinuousWith_bind (uniformContinuousWith_map_left hf y)

/-- Fixing the first completion argument of `map₂ f hf` yields a uniformly continuous map with
modulus `ε ↦ μ₂ (ε / 2)`. -/
theorem uniformContinuousWith_map₂_right [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) (x : BallCompletion X) :
    UniformContinuousWith (fun ε ↦ μ₂ (ε / 2)) (fun y : BallCompletion Y ↦ map₂ f hf x y) where
  μ_pos ε hε := hf.μ₂_pos (ε / 2) (half_pos hε)
  modulus {ε y₁ y₂} hε hy := by
    induction x using BallCompletion.ind with
    | mk_case a =>
      refine BallMetricSpace.ball_closed hε fun δ hδ ↦ ?_
      set η : ℚ := δ / 2
      have hη : 0 < η := half_pos hδ
      have hμη : 0 < μ₁ (η / 2) := hf.μ₁_pos (η / 2) (half_pos hη)
      set a₀ : X := a.approx (μ₁ (η / 2))
      have hclose : BallMetricSpace.ball (μ₁ (η / 2)) (mk a) (pure a₀) := by
        rw [pure_def, ball_mk_iff hμη]
        intro s₁ s₂ hs₁ hs₂
        simp only [BallCompletionRaw.pure_approx]
        have hle : s₁ + μ₁ (η / 2) ≤ μ₁ (η / 2) + s₁ + s₂ := by linarith
        exact BallMetricSpace.ball_mono (add_pos hs₁ hμη) hle (a.cauchy hs₁ hμη)
      have hb1 : BallMetricSpace.ball η
          (map₂ f hf (mk a) y₁) (map₂ f hf (pure a₀) y₁) :=
        (uniformContinuousWith_map₂_left hf y₁).modulus hη hclose
      have hb2 : BallMetricSpace.ball ε
          (map₂ f hf (pure a₀) y₁) (map₂ f hf (pure a₀) y₂) := by
        rw [map₂_pure_left, map₂_pure_left]
        exact (uniformContinuousWith_map (hf.right a₀)).modulus hε hy
      have hb3 : BallMetricSpace.ball η
          (map₂ f hf (pure a₀) y₂) (map₂ f hf (mk a) y₂) :=
        BallMetricSpace.ball_symm hη
          ((uniformContinuousWith_map₂_left hf y₂).modulus hη hclose)
      have htot := BallMetricSpace.ball_three hη hε hη hb1 hb2 hb3
      have hrad : η + ε + η = ε + δ := by dsimp [η]; ring
      rwa [hrad] at htot

/-- `BallCompletion.map₂ f hf` is binary uniformly continuous with moduli `ε ↦ μ₁ (ε / 4)` and
`ε ↦ μ₂ (ε / 4)`. -/
theorem uniformContinuousWith₂_map₂ [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f) :
    UniformContinuousWith₂ (fun ε ↦ μ₁ (ε / 4)) (fun ε ↦ μ₂ (ε / 4)) (map₂ f hf) where
  μ₁_pos ε hε := hf.μ₁_pos (ε / 4) (by linarith)
  μ₂_pos ε hε := hf.μ₂_pos (ε / 4) (by linarith)
  modulus {ε x₁ x₂ y₁ y₂} hε hx hy := by
    have hhalf : 0 < ε / 2 := half_pos hε
    have hε4 : ε / 2 / 2 = ε / 4 := by ring
    rw [← hε4] at hx hy
    exact BallMetricSpace.ball_half hε
      ((uniformContinuousWith_map₂_left hf y₁).modulus hhalf hx)
      ((uniformContinuousWith_map₂_right hf x₂).modulus hhalf hy)

/-- Extensionally equal binary uniformly continuous maps induce equal `map₂` liftings. -/
theorem map₂_congr [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ ν₁ ν₂ : ℚ → ℚ}
    {f₁ f₂ : X → Y → Z}
    (hf₁ : UniformContinuousWith₂ μ₁ μ₂ f₁) (hf₂ : UniformContinuousWith₂ ν₁ ν₂ f₂)
    (heq : ∀ a : X, ∀ b : Y, f₁ a b = f₂ a b)
    (x : BallCompletion X) (y : BallCompletion Y) :
    map₂ f₁ hf₁ x y = map₂ f₂ hf₂ x y := by
  refine bind_congr _ _ (fun a ↦ ?_) x
  rw [map_def, map_def]
  exact bind_congr _ _ (fun b ↦ by simp [heq a b]) y

/-- Universal property of `BallCompletion.map₂`: any map `h : BallCompletion X → BallCompletion Y →
BallCompletion Z` that is uniformly continuous in both coordinates and agrees with `pure (f a b)`
on `(pure a, pure b)` coincides with `map₂ f hf`. -/
theorem map₂_unique [PrelengthSpace X] [PrelengthSpace Y] {μ₁ μ₂ ν₁ ν₂ : ℚ → ℚ}
    {f : X → Y → Z} (hf : UniformContinuousWith₂ μ₁ μ₂ f)
    {h : BallCompletion X → BallCompletion Y → BallCompletion Z}
    (hh₁ : ∀ y : BallCompletion Y, UniformContinuousWith ν₁ (fun x ↦ h x y))
    (hh₂ : ∀ x : BallCompletion X, UniformContinuousWith ν₂ (fun y ↦ h x y))
    (hpure : ∀ (a : X) (b : Y), h (pure a) (pure b) = pure (f a b))
    (x : BallCompletion X) (y : BallCompletion Y) :
    h x y = map₂ f hf x y := by
  have hleft : ∀ a : X, h (pure a) y = map (f a) (hf.right a) y := by
    intro a
    rw [map_def]
    exact bind_unique (uniformContinuousWith_pure.comp (hf.right a)) (hh₂ (pure a))
      (fun b ↦ hpure a b) y
  rw [map₂_def]
  exact bind_unique (uniformContinuousWith_map_left hf y) (hh₁ y) hleft x

end Monad

end BallCompletion

/-- The completion `BallCompletion X` of any prelength space `X` is itself a prelength space. -/
instance instPrelengthSpaceBallCompletion {X : Type u} [BallMetricSpace X] [PrelengthSpace X] :
    PrelengthSpace (BallCompletion X) where
  prelength {a b ε δ₁ δ₂} hε hδ₁ hδ₂ hlt hab := by
    induction a using BallCompletion.ind with
    | mk_case f =>
      induction b using BallCompletion.ind with
      | mk_case g =>
        rw [BallCompletion.ball_mk_iff hε] at hab
        let t : ℚ := min (δ₁ / 2) (min (δ₂ / 2) ((δ₁ + δ₂ - ε) / 5))
        have ht_pos : 0 < t :=
          lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (div_pos (sub_pos.mpr hlt) (by norm_num)))
        have ht1 : t ≤ δ₁ / 2 := min_le_left _ _
        have ht2 : t ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have ht3 : t ≤ (δ₁ + δ₂ - ε) / 5 := (min_le_right _ _).trans (min_le_right _ _)
        have hδ₁' : 0 < δ₁ - t := by linarith
        have hδ₂' : 0 < δ₂ - t := by linarith
        have hlt' : ε + t + t < (δ₁ - t) + (δ₂ - t) := by linarith
        have hε' : 0 < ε + t + t := by linarith
        obtain ⟨c, hac, hcb⟩ := PrelengthSpace.prelength hε' hδ₁' hδ₂' hlt' (hab ht_pos ht_pos)
        refine ⟨BallCompletion.pure c, ?_, ?_⟩
        · rw [← BallCompletion.mk_out (BallCompletion.pure c), BallCompletion.ball_mk_iff hδ₁]
          intro r₁ r₂ hr₁ hr₂
          have hfc : BallMetricSpace.ball (t + r₁ + (δ₁ - t)) (f.approx r₁) c := by
            have h1 := f.cauchy hr₁ ht_pos
            have hrad : (r₁ + t) + (δ₁ - t) = t + r₁ + (δ₁ - t) := by ring
            have htri := BallMetricSpace.ball_triangle (add_pos hr₁ ht_pos) hδ₁' h1 hac
            rwa [hrad] at htri
          have hcc : BallMetricSpace.ball r₂ c
              ((BallCompletion.out (BallCompletion.pure c)).approx r₂) := by
            refine BallMetricSpace.ball_closed hr₂ fun η hη ↦ ?_
            have hball : BallMetricSpace.ball (η / 2)
                (BallCompletion.mk (BallCompletionRaw.pure c))
                (BallCompletion.mk (BallCompletion.out (BallCompletion.pure c))) := by
              rw [BallCompletion.mk_out, ← BallCompletion.pure_def]
              exact BallMetricSpace.ball_refl _ _ (half_pos hη)
            have hq := (BallCompletion.ball_mk_iff (half_pos hη)
              (BallCompletionRaw.pure c)
              (BallCompletion.out (BallCompletion.pure c))).mp hball (half_pos hη) hr₂
            have hrad' : η / 2 + η / 2 + r₂ = r₂ + η := by ring
            rwa [BallCompletionRaw.pure_approx, hrad'] at hq
          have htri := BallMetricSpace.ball_triangle (add_pos (add_pos ht_pos hr₁) hδ₁') hr₂ hfc hcc
          have hrad : (t + r₁ + (δ₁ - t)) + r₂ = δ₁ + r₁ + r₂ := by ring
          rwa [hrad] at htri
        · rw [← BallCompletion.mk_out (BallCompletion.pure c), BallCompletion.ball_mk_iff hδ₂]
          intro r₁ r₂ hr₁ hr₂
          have hcg : BallMetricSpace.ball ((δ₂ - t) + (t + r₂)) c (g.approx r₂) := by
            have h1 := g.cauchy ht_pos hr₂
            exact BallMetricSpace.ball_triangle hδ₂' (add_pos ht_pos hr₂) hcb h1
          have hcc : BallMetricSpace.ball r₁
              ((BallCompletion.out (BallCompletion.pure c)).approx r₁) c := by
            refine BallMetricSpace.ball_closed hr₁ fun η hη ↦ ?_
            have hball : BallMetricSpace.ball (η / 2)
                (BallCompletion.mk (BallCompletion.out (BallCompletion.pure c)))
                (BallCompletion.mk (BallCompletionRaw.pure c)) := by
              rw [BallCompletion.mk_out, ← BallCompletion.pure_def]
              exact BallMetricSpace.ball_refl _ _ (half_pos hη)
            have hq := (BallCompletion.ball_mk_iff (half_pos hη)
              (BallCompletion.out (BallCompletion.pure c))
              (BallCompletionRaw.pure c)).mp hball hr₁ (half_pos hη)
            have hrad' : η / 2 + r₁ + η / 2 = r₁ + η := by ring
            rwa [BallCompletionRaw.pure_approx, hrad'] at hq
          have htri := BallMetricSpace.ball_triangle hr₁ (add_pos hδ₂' (add_pos ht_pos hr₂)) hcc hcg
          have hrad : r₁ + ((δ₂ - t) + (t + r₂)) = δ₂ + r₁ + r₂ := by ring
          rwa [hrad] at htri

namespace BallCompletion

section MonadJoin

variable {X : Type u} [BallMetricSpace X]

/-- Monadic multiplication `BallCompletion.join : 𝒞 (𝒞 X) → 𝒞 X`. -/
@[expose] noncomputable def join [PrelengthSpace X]
    (m : BallCompletion (BallCompletion X)) : BallCompletion X :=
  bind _root_.id UniformContinuousWith.id m

/-- Unfolding `join` in terms of `bind`. -/
theorem join_def [PrelengthSpace X] :
    (join (X := X) : BallCompletion (BallCompletion X) → BallCompletion X) =
      bind _root_.id UniformContinuousWith.id := rfl

/-- Left unit law for `join`: `join (pure x) = x`. -/
@[simp]
theorem join_pure [PrelengthSpace X] (x : BallCompletion X) :
    join (pure x) = x :=
  bind_pure UniformContinuousWith.id x

/-- Right unit law for `join`: `join (map pure uniformContinuousWith_pure x) = x`. -/
@[simp]
theorem join_map_pure [PrelengthSpace X]
    (x : BallCompletion X) :
    join (map pure uniformContinuousWith_pure x) = x := by
  rw [join_def, map_def, bind_assoc]
  exact (bind_congr _ _ (fun a ↦ bind_pure UniformContinuousWith.id (pure a)) x).trans
    (bind_pure_right x)

/-- Raw limit Cauchy approximation extracted diagonally from a Cauchy approximation in
`BallCompletion X`. -/
noncomputable def limitRaw (F : BallCompletionRaw (BallCompletion X)) :
    BallCompletionRaw X where
  approx ε := (out (F.approx (ε / 2))).approx (ε / 2)
  cauchy {ε₁ ε₂} h₁ h₂ := by
    have hr₁ : 0 < ε₁ / 2 := half_pos h₁
    have hr₂ : 0 < ε₂ / 2 := half_pos h₂
    have hc := F.cauchy hr₁ hr₂
    rw [← mk_out (F.approx (ε₁ / 2)), ← mk_out (F.approx (ε₂ / 2)),
      ball_mk_iff (add_pos hr₁ hr₂)] at hc
    have heval := hc hr₁ hr₂
    have hrad : (ε₁ / 2 + ε₂ / 2) + ε₁ / 2 + ε₂ / 2 = ε₁ + ε₂ := by ring
    rwa [hrad] at heval

/-- Limit of a Cauchy approximation in `BallCompletion X`. -/
noncomputable def limit (F : BallCompletionRaw (BallCompletion X)) : BallCompletion X :=
  mk (limitRaw F)

/-- `limit F` lies within radius $\varepsilon$ of $F(\varepsilon)$ for every $\varepsilon > 0$. -/
theorem ball_limit (F : BallCompletionRaw (BallCompletion X)) {ε : ℚ} (hε : 0 < ε) :
    BallMetricSpace.ball ε (limit F) (F.approx ε) := by
  rw [limit, ← mk_out (F.approx ε), ball_mk_iff hε]
  intro δ₁ δ₂ h₁ h₂
  have hr₁ : 0 < δ₁ / 2 := half_pos h₁
  have hc := F.cauchy hr₁ hε
  rw [← mk_out (F.approx (δ₁ / 2)), ← mk_out (F.approx ε),
    ball_mk_iff (add_pos hr₁ hε)] at hc
  have heval := hc hr₁ h₂
  have hrad : (δ₁ / 2 + ε) + δ₁ / 2 + δ₂ = ε + δ₁ + δ₂ := by ring
  rwa [hrad] at heval

/-- Embedding `limit F` via `pure` recovers the equivalence class of `F`. -/
@[simp]
theorem pure_limit (F : BallCompletionRaw (BallCompletion X)) :
    pure (limit F) = mk F := by
  refine BallMetricSpace.ball_eq fun ε hε ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  have h1 : BallMetricSpace.ball (ε / 2) (pure (limit F)) (pure (F.approx (ε / 2))) :=
    (ball_pure_iff hhalf _ _).mpr (ball_limit F hhalf)
  have h2 : BallMetricSpace.ball (ε / 2) (pure (F.approx (ε / 2))) (mk F) := by
    rw [pure_def, ball_mk_iff hhalf]
    intro δ₁ δ₂ h₁ h₂
    simp only [BallCompletionRaw.pure_approx]
    have hle : ε / 2 + δ₂ ≤ ε / 2 + δ₁ + δ₂ := by linarith
    exact BallMetricSpace.ball_mono (add_pos hhalf h₂) hle (F.cauchy hhalf h₂)
  exact BallMetricSpace.ball_half hε h1 h2

end MonadJoin

end BallCompletion

/-! ### Completeness of Ball-Relation Metric Spaces -/

/-- A ball-relation metric space $X$ is *complete* if every Cauchy approximation
`F : BallCompletionRaw X` converges to a limit point $y \in X$ in the sense that
$B_\varepsilon(y, F(\varepsilon))$ for all $\varepsilon > 0$. -/
class CompleteBallMetricSpace (X : Type u) [BallMetricSpace X] : Prop where
  /-- Every Cauchy approximation admits a limit point. -/
  complete : ∀ F : BallCompletionRaw X, ∃ y : X,
    ∀ ε : ℚ, 0 < ε → BallMetricSpace.ball ε y (F.approx ε)

/-- `BallCompletion X` is complete for any ball-relation metric space $X$. -/
instance instCompleteBallMetricSpaceBallCompletion {X : Type u} [BallMetricSpace X] :
    CompleteBallMetricSpace (BallCompletion X) where
  complete F := ⟨BallCompletion.limit F, fun _ hε ↦ BallCompletion.ball_limit F hε⟩

end Metric
