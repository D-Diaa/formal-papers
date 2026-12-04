module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Invariant Open Neighbourhoods for Finite Local Multiplicative Families

Given a family of maps `f : M → X → X` defined and continuous on open domains `T : M → Set X`
around a point `x` in a topological space `X`, this module constructs the explicit shrunk core
`Set.localInvariantCore f T V` inside a target set `V` and proves that when `M` is finite and
equipped with a binary multiplication matching composition on `V`, `Set.localInvariantCore f T V`
is an open neighbourhood of `x` contained in `V` and in every `T g` that is mapped into itself by
every `f h`. It also upgrades filter-germ composition identities near a common fixed point `x` to
an explicit invariant open sub-neighbourhood inside any prescribed neighbourhood of `x`.

## Main declarations

* `Set.localInvariantCore`: explicit shrunk core `V ∩ ⋂ g, T g ∩ f g ⁻¹' V` of `V` with respect
  to a family of maps `f` and domains `T`.
* `Set.localInvariantCore_def`: definitional intersection formula for `Set.localInvariantCore`.
* `Set.mem_localInvariantCore`: pointwise membership characterization for
  `Set.localInvariantCore`.
* `Set.localInvariantCore_subset`: inclusion `Set.localInvariantCore f T V ⊆ V`.
* `Set.localInvariantCore_subset_domain`: inclusion `Set.localInvariantCore f T V ⊆ T g` for each
  index `g`.
* `Set.mapsTo_localInvariantCore_target`: each `f g` maps `Set.localInvariantCore f T V` into `V`.
* `Set.mem_localInvariantCore_of_fixed`: a point in `V` lying in every `T g` and fixed by every
  `f g` belongs to `Set.localInvariantCore f T V`.
* `IsOpen.localInvariantCore`: openness of `Set.localInvariantCore f T V` when `M` is finite, `V`
  and each `T g` are open, and each `f g` is continuous on `T g`.
* `Set.mapsTo_localInvariantCore_self`: self-invariance of `Set.localInvariantCore f T V` under
  each `f h` when `f` maps `V` into every `T g` and respects multiplication on `V`.
* `Topology.isOpen_localInvariantCore_mapsTo_of_continuousOn_mul`: combined openness, membership,
  domain inclusion, and self-invariance of `Set.localInvariantCore f T V`.
* `Topology.exists_isOpen_mapsTo_of_continuousOn_mul`: existence of an open neighbourhood `U` of `x`
  inside `V` and every `T g` mapped into itself by every `f h`.
* `Topology.exists_isOpen_sub_nhds_mapsTo_of_eventually_mul`: shrinking an arbitrary neighbourhood
  `N ∈ 𝓝 x` around a common fixed point `x` to an invariant open neighbourhood on which every `f h`
  is continuous and local multiplicative composition holds pointwise.
* `Topology.exists_localInvariantCore_real_involution`: nontrivial positive witness on `ℝ` for the
  involutive Möbius action of `ℤˣ` on `Set.Iio 1`, shrinking a non-invariant interval `V` to an
  invariant open core.
* `Topology.not_isOpen_localInvariantCore_nat_mul_real`: negative witness on `ℝ` for the
  multiplicative monoid `ℕ`, showing that `[Finite M]` cannot be omitted from
  `IsOpen.localInvariantCore`.
-/

public section

open Filter Set Topology

namespace Set

section Core

variable {X M : Type*}

/-- Given an `M`-indexed family of maps `f : M → X → X`, domains `T : M → Set X`, and a target
subset `V : Set X`, the shrunk core `Set.localInvariantCore f T V` consists of all points in `V`
that belong to every domain `T g` and are sent into `V` by every `f g`. -/
def localInvariantCore (f : M → X → X) (T : M → Set X) (V : Set X) : Set X :=
  V ∩ ⋂ g, T g ∩ f g ⁻¹' V

/-- Explicit intersection formula for `Set.localInvariantCore`. -/
theorem localInvariantCore_def (f : M → X → X) (T : M → Set X) (V : Set X) :
    localInvariantCore f T V = V ∩ ⋂ g, T g ∩ f g ⁻¹' V := by
  rfl

/-- A point belongs to `Set.localInvariantCore f T V` if and only if it lies in `V` and, for every
index `g`, lies in `T g` and is mapped into `V` by `f g`. -/
theorem mem_localInvariantCore {f : M → X → X} {T : M → Set X} {V : Set X} {y : X} :
    y ∈ localInvariantCore f T V ↔ y ∈ V ∧ ∀ g, y ∈ T g ∧ f g y ∈ V := by
  simp [localInvariantCore]

/-- The shrunk core `Set.localInvariantCore f T V` is contained in `V`. -/
theorem localInvariantCore_subset {f : M → X → X} {T : M → Set X} {V : Set X} :
    localInvariantCore f T V ⊆ V :=
  inter_subset_left

/-- For every index `g`, the shrunk core `Set.localInvariantCore f T V` is contained in `T g`. -/
theorem localInvariantCore_subset_domain {f : M → X → X} {T : M → Set X} {V : Set X} (g : M) :
    localInvariantCore f T V ⊆ T g :=
  fun _ hy ↦ (mem_localInvariantCore.1 hy).2 g |>.1

/-- For every index `g`, `f g` maps `Set.localInvariantCore f T V` into `V`. -/
theorem mapsTo_localInvariantCore_target {f : M → X → X} {T : M → Set X} {V : Set X} (g : M) :
    MapsTo (f g) (localInvariantCore f T V) V :=
  fun _ hy ↦ (mem_localInvariantCore.1 hy).2 g |>.2

/-- Any point of `V` belonging to every `T g` and fixed by every `f g` belongs to
`Set.localInvariantCore f T V`. -/
theorem mem_localInvariantCore_of_fixed {f : M → X → X} {T : M → Set X} {V : Set X} {x : X}
    (hxV : x ∈ V) (hxT : ∀ g, x ∈ T g) (hfx : ∀ g, f g x = x) :
    x ∈ localInvariantCore f T V :=
  mem_localInvariantCore.2 ⟨hxV, fun g ↦ ⟨hxT g, (hfx g).symm ▸ hxV⟩⟩

end Core

section Mul

variable {X M : Type*} [Mul M]

/-- If every `f h` maps `V` into every domain `T g` and `f` satisfies `f (g * h) y = f g (f h y)`
for all `y ∈ V`, then every `f h` maps `Set.localInvariantCore f T V` into itself. -/
theorem mapsTo_localInvariantCore_self {f : M → X → X} {T : M → Set X} {V : Set X}
    (hVT : ∀ y ∈ V, ∀ g h, f h y ∈ T g)
    (hmul : ∀ y ∈ V, ∀ g h, f (g * h) y = f g (f h y)) (h : M) :
    MapsTo (f h) (localInvariantCore f T V) (localInvariantCore f T V) := by
  intro y hy
  rcases mem_localInvariantCore.1 hy with ⟨hyV, hyT⟩
  refine mem_localInvariantCore.2 ⟨(hyT h).2, fun g ↦ ⟨hVT y hyV g h, ?_⟩⟩
  rw [← hmul y hyV g h]
  exact (hyT (g * h)).2

end Mul

end Set

section Topological

variable {X M : Type*} [TopologicalSpace X]

/-- If `M` is finite, `V` and every `T g` are open in `X`, and each `f g` is continuous on `T g`,
then `Set.localInvariantCore f T V` is open in `X`. -/
theorem IsOpen.localInvariantCore [Finite M] {f : M → X → X} {T : M → Set X} {V : Set X}
    (hV : IsOpen V) (hT : ∀ g, IsOpen (T g)) (hf : ∀ g, ContinuousOn (f g) (T g)) :
    IsOpen (Set.localInvariantCore f T V) :=
  hV.inter <| isOpen_iInter_of_finite fun g ↦ (hf g).isOpen_inter_preimage (hT g) hV

section MulFinite

variable [Mul M] [Finite M]

namespace Topology

/-- Under a finite index type `M` with multiplication, if `V` is an open neighbourhood of `x`,
each `f g` is continuous on an open neighbourhood `T g` of `x` with `f g x ∈ V`, each `f h` maps
`V` into every `T g`, and `f (g * h) y = f g (f h y)` holds on `V`, then
`Set.localInvariantCore f T V` is an open neighbourhood of `x` inside `V` and every `T g` that is
mapped into itself by every `f h`. -/
theorem isOpen_localInvariantCore_mapsTo_of_continuousOn_mul {f : M → X → X} {T : M → Set X}
    {V : Set X} {x : X} (hV : IsOpen V) (hxV : x ∈ V) (hT : ∀ g, IsOpen (T g))
    (hf : ∀ g, ContinuousOn (f g) (T g)) (hxT : ∀ g, x ∈ T g) (hfxV : ∀ g, f g x ∈ V)
    (hVT : ∀ y ∈ V, ∀ g h, f h y ∈ T g)
    (hmul : ∀ y ∈ V, ∀ g h, f (g * h) y = f g (f h y)) :
    IsOpen (Set.localInvariantCore f T V) ∧
      x ∈ Set.localInvariantCore f T V ∧
      Set.localInvariantCore f T V ⊆ V ∧
      (∀ g, Set.localInvariantCore f T V ⊆ T g) ∧
      ∀ h, MapsTo (f h) (Set.localInvariantCore f T V) (Set.localInvariantCore f T V) :=
  ⟨hV.localInvariantCore hT hf,
    Set.mem_localInvariantCore.2 ⟨hxV, fun g ↦ ⟨hxT g, hfxV g⟩⟩,
    Set.localInvariantCore_subset,
    Set.localInvariantCore_subset_domain,
    Set.mapsTo_localInvariantCore_self hVT hmul⟩

/-- Under a finite index type `M` with multiplication, if `V` is an open neighbourhood of `x`,
each `f g` is continuous on an open neighbourhood `T g` of `x` with `f g x ∈ V`, each `f h` maps
`V` into every `T g`, and `f (g * h) y = f g (f h y)` holds on `V`, then there exists an open
neighbourhood `U` of `x` contained in `V` and in every `T g` that is mapped into itself by every
`f h`. -/
theorem exists_isOpen_mapsTo_of_continuousOn_mul {f : M → X → X} {T : M → Set X} {V : Set X}
    {x : X} (hV : IsOpen V) (hxV : x ∈ V) (hT : ∀ g, IsOpen (T g))
    (hf : ∀ g, ContinuousOn (f g) (T g)) (hxT : ∀ g, x ∈ T g) (hfxV : ∀ g, f g x ∈ V)
    (hVT : ∀ y ∈ V, ∀ g h, f h y ∈ T g)
    (hmul : ∀ y ∈ V, ∀ g h, f (g * h) y = f g (f h y)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (∀ g, U ⊆ T g) ∧ ∀ h, MapsTo (f h) U U :=
  ⟨Set.localInvariantCore f T V,
    isOpen_localInvariantCore_mapsTo_of_continuousOn_mul hV hxV hT hf hxT hfxV hVT hmul⟩

/-- If finitely many maps `f g` indexed by `M` fix `x`, are each continuous on some open
neighbourhood of `x`, and satisfy `f (g * h) y = f g (f h y)` eventually near `x` for every pair
`g, h`, then every neighbourhood `N ∈ 𝓝 x` contains an open neighbourhood `U` of `x` on which each
`f h` is continuous, maps `U` into `U`, and satisfies `f (g * h) y = f g (f h y)` pointwise. -/
theorem exists_isOpen_sub_nhds_mapsTo_of_eventually_mul {f : M → X → X} {N : Set X} {x : X}
    (hN : N ∈ 𝓝 x) (hfx : ∀ g, f g x = x)
    (hcont : ∀ g, ∃ T, IsOpen T ∧ x ∈ T ∧ ContinuousOn (f g) T)
    (hmul : ∀ g h, ∀ᶠ y in 𝓝 x, f (g * h) y = f g (f h y)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ (∀ h, ContinuousOn (f h) U) ∧
      (∀ h, MapsTo (f h) U U) ∧ ∀ y ∈ U, ∀ g h, f (g * h) y = f g (f h y) := by
  choose T hTo hxT hfT using hcont
  have hev : ∀ᶠ y in 𝓝 x, y ∈ N ∧ (∀ g h, f h y ∈ T g) ∧
      ∀ g h, f (g * h) y = f g (f h y) :=
    Eventually.and hN <| (eventually_all.2 fun g ↦ eventually_all.2 fun h ↦
      ((hfT h).continuousAt ((hTo h).mem_nhds (hxT h))).eventually
        ((hTo g).mem_nhds ((hfx h).symm ▸ hxT g))).and
      (eventually_all.2 fun g ↦ eventually_all.2 fun h ↦ hmul g h)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hev
  refine ⟨Set.localInvariantCore f T V, hVo.localInvariantCore hTo hfT,
    Set.mem_localInvariantCore_of_fixed hxV hxT hfx,
    Set.localInvariantCore_subset.trans fun y hy ↦ (hV hy).1,
    fun h ↦ (hfT h).mono (Set.localInvariantCore_subset_domain h),
    Set.mapsTo_localInvariantCore_self (fun y hy ↦ (hV hy).2.1) (fun y hy ↦ (hV hy).2.2),
    fun y hy ↦ (hV (Set.localInvariantCore_subset hy)).2.2⟩

end Topology

end MulFinite

end Topological

section Witnesses

namespace Topology

/-- Nontrivial witness on `ℝ`: the finite multiplicative group `ℤˣ` acts locally on `Iio (1 : ℝ)`
around `0` via `y ↦ y` at `1` and the Möbius involution `y ↦ -y / (1 - y)` at `-1`. The open
interval `V = Ioo (-1 / 2) (1 / 2)` is not mapped into itself by the `-1` generator, whereas
`Set.localInvariantCore` shrinks `V` to an open `ℤˣ`-invariant neighbourhood of `0`. -/
theorem exists_localInvariantCore_real_involution :
    ∃ (f : ℤˣ → ℝ → ℝ) (T : ℤˣ → Set ℝ) (V : Set ℝ),
      IsOpen V ∧ (0 : ℝ) ∈ V ∧ (∀ g, IsOpen (T g)) ∧
      (∀ g, ContinuousOn (f g) (T g)) ∧ (∀ g, (0 : ℝ) ∈ T g) ∧ (∀ g, f g 0 = 0) ∧
      (∀ y ∈ V, ∀ g h, f h y ∈ T g) ∧
      (∀ y ∈ V, ∀ g h, f (g * h) y = f g (f h y)) ∧
      ¬ MapsTo (f (-1)) V V ∧
      IsOpen (Set.localInvariantCore f T V) ∧
      (0 : ℝ) ∈ Set.localInvariantCore f T V ∧
      ∀ h, MapsTo (f h) (Set.localInvariantCore f T V) (Set.localInvariantCore f T V) := by
  have : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then (1 : ℤˣ) else -1) fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  let f : ℤˣ → ℝ → ℝ := fun u y ↦ if u = 1 then y else -y / (1 - y)
  let T : ℤˣ → Set ℝ := fun _ ↦ Set.Iio 1
  let V : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
  have hVo : IsOpen V := isOpen_Ioo
  have h0V : (0 : ℝ) ∈ V := by constructor <;> norm_num
  have hTo : ∀ g, IsOpen (T g) := fun _ ↦ isOpen_Iio
  have hfT : ∀ g, ContinuousOn (f g) (T g) := by
    intro g
    by_cases hg : g = 1
    · simpa [f, hg] using continuousOn_id' (T 1)
    · simp only [f, hg, ↓reduceIte]
      exact continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id)
        fun y hy ↦ sub_ne_zero.2 (ne_of_gt hy)
  have h0T : ∀ g, (0 : ℝ) ∈ T g := fun _ ↦ by simp [T]
  have hf0 : ∀ g, f g 0 = 0 := by
    intro g
    by_cases hg : g = 1 <;> simp [f, hg]
  have hVT : ∀ y ∈ V, ∀ g h, f h y ∈ T g := by
    intro y hy _ h
    have hy1 : y < 1 := hy.2.trans (by norm_num)
    by_cases hh : h = 1
    · simpa [f, T, hh] using hy1
    · simp only [f, T, hh, ↓reduceIte, Set.mem_Iio]
      have hpos : 0 < 1 - y := sub_pos.2 hy1
      rw [div_lt_iff₀ hpos]
      linarith
  have hmul : ∀ y ∈ V, ∀ g h, f (g * h) y = f g (f h y) := by
    intro y hy g h
    have hy1 : 1 - y ≠ 0 := sub_ne_zero.2 (ne_of_gt (hy.2.trans (by norm_num)))
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or h with rfl | rfl
    · simp [f]
    · simp [f]
    · simp [f]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have hsq : (-1 : ℤˣ) * -1 = 1 := by decide
      simp only [f, hsq, hne, ↓reduceIte]
      have h1 : 1 - -y / (1 - y) = 1 / (1 - y) := by
        field_simp
        ring
      rw [h1]
      field_simp
  have hnotMaps : ¬ MapsTo (f (-1)) V V := by
    intro hm
    have hmem : (1 / 3 : ℝ) ∈ V := by constructor <;> norm_num
    have himg := hm hmem
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [f, hne, ↓reduceIte, V, Set.mem_Ioo] at himg
    norm_num at himg
  refine ⟨f, T, V, hVo, h0V, hTo, hfT, h0T, hf0, hVT, hmul, hnotMaps,
    hVo.localInvariantCore hTo hfT, Set.mem_localInvariantCore_of_fixed h0V h0T hf0,
    Set.mapsTo_localInvariantCore_self hVT hmul⟩

/-- Negative witness on `ℝ`: for the infinite multiplicative monoid `ℕ` acting globally on `ℝ` via
`f n y = n * y` with `T n = univ` and `V = Ioo (-1) 1`, all continuity, fixed-point, domain, and
multiplicative hypotheses hold around `0`, yet `Set.localInvariantCore f T V = {0}` is not open in
`ℝ`. Thus `[Finite M]` cannot be dropped in `IsOpen.localInvariantCore`. -/
theorem not_isOpen_localInvariantCore_nat_mul_real :
    ∃ (f : ℕ → ℝ → ℝ) (T : ℕ → Set ℝ) (V : Set ℝ),
      IsOpen V ∧ (0 : ℝ) ∈ V ∧ (∀ n, IsOpen (T n)) ∧ (∀ n, ContinuousOn (f n) (T n)) ∧
      (∀ n, (0 : ℝ) ∈ T n) ∧ (∀ n, f n 0 = 0) ∧
      (∀ y ∈ V, ∀ m n, f n y ∈ T m) ∧
      (∀ y ∈ V, ∀ m n, f (m * n) y = f m (f n y)) ∧
      Set.localInvariantCore f T V = {0} ∧
      ¬ IsOpen (Set.localInvariantCore f T V) := by
  let f : ℕ → ℝ → ℝ := fun n y ↦ (n : ℝ) * y
  let T : ℕ → Set ℝ := fun _ ↦ Set.univ
  let V : Set ℝ := Set.Ioo (-1) 1
  have hcore : Set.localInvariantCore f T V = {0} := by
    ext y
    simp only [Set.mem_localInvariantCore, Set.mem_singleton_iff, f, T, V, Set.mem_univ,
      true_and, Set.mem_Ioo]
    constructor
    · rintro ⟨_, hbd⟩
      by_contra hy0
      have habs : 0 < |y| := abs_pos.2 hy0
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |y|)
      have hmul_gt : 1 < (n : ℝ) * |y| := (div_lt_iff₀ habs).1 hn
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · have hny : (n : ℝ) * y < -1 := by
          rw [abs_of_neg hneg, mul_neg] at hmul_gt
          linarith
        linarith [(hbd n).1]
      · have hny : 1 < (n : ℝ) * y := by
          rwa [abs_of_pos hpos] at hmul_gt
        linarith [(hbd n).2]
    · rintro rfl
      refine ⟨by norm_num, fun n ↦ ?_⟩
      simp
  refine ⟨f, T, V, isOpen_Ioo, by constructor <;> norm_num, fun _ ↦ isOpen_univ,
    fun n ↦ (continuous_const.mul continuous_id).continuousOn, fun _ ↦ Set.mem_univ 0,
    fun n ↦ mul_zero (n : ℝ), fun _ _ _ _ ↦ Set.mem_univ _,
    fun y _ m n ↦ by simp [f, Nat.cast_mul, mul_assoc], hcore, ?_⟩
  rw [hcore]
  exact not_isOpen_singleton 0

end Topology

end Witnesses

end
