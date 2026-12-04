module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import TauCeti.Geometry.Convex.Cone.Basic

/-!
# Order Units and Archimedean Pointed Cones

This module develops the intrinsic order-unit and Archimedean theory of pointed cones
`PointedCone R E` in modules over ordered rings and Archimedean linearly ordered fields:

- **Order units (`PaperLib.PointedCone.IsOrderUnit`)**: elements `u ∈ C` absorbing every
  ambient vector `x ∈ E` into a cone order interval via `r • u - x ∈ C` for some `0 ≤ r`,
  together with symmetric interval absorption (`r • u - x ∈ C ∧ r • u + x ∈ C`), difference
  generation `p - q = x`, module span generation `Submodule.span R (C : Set E) = ⊤`,
  characterization of `0` as an order unit (`C = ⊤`), non-vanishing on nontrivial salient cones,
  upward stability, positive unit and positive field-scalar rescaling, convexity of the set of
  order units over commutative ordered rings, surjective linear pushforwards, linear-equivalence
  invariance, and product characterizations.
- **Archimedean pointed cones (`PaperLib.PointedCone.IsArchimedean`)**: pointed cones satisfying
  `y ∈ C → (∀ n : ℕ, n • x + y ∈ C) → x ∈ C`, closed under submodule coercion, `⊥`, `⊤`, linear
  preimages, linear equivalences, binary/indexed/`Set` infima, finite products, and satisfied by
  `PointedCone.positive R R` for Archimedean linearly ordered rings.
- **Infinitesimal perturbation criterion and lineality kernel**: over an Archimedean linearly
  ordered field `R`, in the presence of an order unit `u` of `C`,
  `PaperLib.PointedCone.IsArchimedean C` is equivalent to ray perturbation closure
  `(∀ ε : R, 0 < ε → x + ε • u ∈ C) → x ∈ C`, and for Archimedean cones the elements trapped in
  every infinitesimal `u`-interval `{x | ∀ ε > 0, ε • u - x ∈ C ∧ ε • u + x ∈ C}` coincide with
  `C.lineal` (and with `{0}` when `C` is salient).
- **Nontrivial concrete separation witnesses on `ℚ × ℚ`**: the standard quadrant cone
  `(PointedCone.positive ℚ ℚ).prod (PointedCone.positive ℚ ℚ)` (salient, Archimedean, `(1, 1)` is
  an order unit, boundary ray `(1, 0) ∈ C \ {0}` is not an order unit) and the lexicographic cone
  `PaperLib.PointedCone.lexCone` (salient, `(1, 0)` is an order unit, yet not Archimedean).

## Main declarations

- `PaperLib.PointedCone.IsOrderUnit`, `PaperLib.PointedCone.isOrderUnit_iff`: order units of
  pointed cones.
- `PaperLib.PointedCone.IsOrderUnit.exists_nonneg_smul_sub_and_add_mem`,
  `PaperLib.PointedCone.IsOrderUnit.exists_mem_sub_eq`,
  `PaperLib.PointedCone.IsOrderUnit.span_eq_top`: symmetric absorption, difference generation, and
  ambient span generation.
- `PaperLib.PointedCone.isOrderUnit_zero_iff`,
  `PaperLib.PointedCone.IsOrderUnit.ne_zero_of_salient`,
  `PaperLib.PointedCone.IsOrderUnit.of_sub_mem`, `PaperLib.PointedCone.IsOrderUnit.add_mem`,
  `PaperLib.PointedCone.IsOrderUnit.units_smul`,
  `PaperLib.PointedCone.IsOrderUnit.units_smul_of_pos`,
  `PaperLib.PointedCone.isOrderUnit_smul_iff_of_pos`,
  `PaperLib.PointedCone.convex_setOf_isOrderUnit`: zero criterion, upward stability, scalar
  rescaling, and convexity.
- `PaperLib.PointedCone.IsOrderUnit.map_of_surjective`,
  `PaperLib.PointedCone.isOrderUnit_map_equiv_iff`, `PaperLib.PointedCone.isOrderUnit_prod_iff`:
  pushforwards, isomorphisms, and products for order units.
- `PaperLib.PointedCone.IsArchimedean`, `PaperLib.PointedCone.isArchimedean_iff`,
  `PaperLib.PointedCone.isArchimedean_ofSubmodule`, `PaperLib.PointedCone.IsArchimedean.comap`,
  `PaperLib.PointedCone.isArchimedean_map_equiv_iff`, `PaperLib.PointedCone.IsArchimedean.inf`,
  `PaperLib.PointedCone.isArchimedean_iInf`, `PaperLib.PointedCone.isArchimedean_sInf`,
  `PaperLib.PointedCone.isArchimedean_prod_iff`, `PaperLib.PointedCone.isArchimedean_positive`:
  Archimedean pointed cones and their closure properties.
- `PaperLib.PointedCone.add_pos_smul_mem_of_mem`,
  `PaperLib.PointedCone.isArchimedean_iff_forall_pos_smul_mem`,
  `PaperLib.PointedCone.IsArchimedean.mem_iff_forall_pos_smul_mem`,
  `PaperLib.PointedCone.IsArchimedean.forall_pos_smul_sub_and_add_mem_iff_mem_lineal`,
  `PaperLib.PointedCone.IsArchimedean.forall_pos_smul_sub_and_add_mem_iff_eq_zero`:
  `ε`-perturbation characterization and lineality kernel identity.
- `PaperLib.PointedCone.lexCone`, `PaperLib.PointedCone.salient_lexCone`,
  `PaperLib.PointedCone.isOrderUnit_lexCone_one_zero`,
  `PaperLib.PointedCone.not_isArchimedean_lexCone`: concrete quadrant and lexicographic cone
  witnesses on `ℚ × ℚ`.
-/

public section

namespace PaperLib.PointedCone

section OrderUnitOrderedRing

variable {R E F : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- An element `u ∈ E` is an order unit of a pointed cone `C` in an `R`-module `E` if `u ∈ C`
and for every `x ∈ E` there exists `r : R` with `0 ≤ r` such that `r • u - x ∈ C`. -/
@[expose] def IsOrderUnit (C : PointedCone R E) (u : E) : Prop :=
  u ∈ C ∧ ∀ x : E, ∃ r : R, 0 ≤ r ∧ r • u - x ∈ C

/-- Definitional equality for `PaperLib.PointedCone.IsOrderUnit`. -/
lemma isOrderUnit_def (C : PointedCone R E) (u : E) :
    IsOrderUnit C u = (u ∈ C ∧ ∀ x : E, ∃ r : R, 0 ≤ r ∧ r • u - x ∈ C) :=
  rfl

/-- Unfolding equivalence for `PaperLib.PointedCone.IsOrderUnit`. -/
@[grind =]
lemma isOrderUnit_iff (C : PointedCone R E) (u : E) :
    IsOrderUnit C u ↔ u ∈ C ∧ ∀ x : E, ∃ r : R, 0 ≤ r ∧ r • u - x ∈ C :=
  Iff.rfl

/-- Every order unit of `C` belongs to `C`. -/
lemma IsOrderUnit.mem {C : PointedCone R E} {u : E} (hu : IsOrderUnit C u) : u ∈ C :=
  hu.1

/-- An order unit `u` of `C` absorbs every element `x ∈ E` from above via `r • u - x ∈ C` for
some `r ≥ 0`. -/
lemma IsOrderUnit.exists_nonneg_smul_sub_mem {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) : ∃ r : R, 0 ≤ r ∧ r • u - x ∈ C :=
  hu.2 x

/-- Symmetric interval absorption: if `u` is an order unit of `C`, then every `x ∈ E` satisfies
both `r • u - x ∈ C` and `r • u + x ∈ C` for a single nonnegative scalar `r : R`. -/
theorem IsOrderUnit.exists_nonneg_smul_sub_and_add_mem {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    ∃ r : R, 0 ≤ r ∧ r • u - x ∈ C ∧ r • u + x ∈ C := by
  obtain ⟨r₁, hr₁, h₁⟩ := hu.exists_nonneg_smul_sub_mem x
  obtain ⟨r₂, hr₂, h₂⟩ := hu.exists_nonneg_smul_sub_mem (-x)
  rw [sub_neg_eq_add] at h₂
  refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_, ?_⟩
  · have hsub : (r₁ + r₂) • u - x = (r₁ • u - x) + r₂ • u := by
      rw [add_smul]
      abel
    rw [hsub]
    exact C.add_mem h₁ (C.smul_mem hr₂ hu.mem)
  · have hadd : (r₁ + r₂) • u + x = r₁ • u + (r₂ • u + x) := by
      rw [add_smul, add_assoc]
    rw [hadd]
    exact C.add_mem (C.smul_mem hr₁ hu.mem) h₂

/-- Difference generation: if `C` possesses an order unit, every vector `x ∈ E` is the difference
`p - q` of two elements `p, q ∈ C`. -/
theorem IsOrderUnit.exists_mem_sub_eq {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) : ∃ p ∈ C, ∃ q ∈ C, p - q = x := by
  obtain ⟨r, hr, hq⟩ := hu.exists_nonneg_smul_sub_mem x
  refine ⟨r • u, C.smul_mem hr hu.mem, r • u - x, hq, ?_⟩
  abel

/-- Span generation: if `C` possesses an order unit, the `R`-submodule spanned by `C` is all of
`E`. -/
theorem IsOrderUnit.span_eq_top {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) : Submodule.span R (C : Set E) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, hp, q, hq, rfl⟩ := hu.exists_mem_sub_eq x
  exact Submodule.sub_mem _ (Submodule.subset_span hp) (Submodule.subset_span hq)

/-- Every element of `E` is an order unit of the top pointed cone `⊤`. -/
@[simp]
theorem isOrderUnit_top (x : E) : IsOrderUnit (⊤ : PointedCone R E) x :=
  ⟨Submodule.mem_top, fun _ ↦ ⟨0, le_rfl, Submodule.mem_top⟩⟩

/-- Zero is an order unit of `C` if and only if `C = ⊤`. -/
@[simp]
theorem isOrderUnit_zero_iff (C : PointedCone R E) : IsOrderUnit C 0 ↔ C = ⊤ := by
  constructor
  · intro h0
    ext x
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨r, _, hr⟩ := h0.exists_nonneg_smul_sub_mem (-x)
    simpa using hr
  · rintro rfl
    exact isOrderUnit_top 0

/-- Over a nontrivial module `E`, every order unit of a salient pointed cone is nonzero. -/
theorem IsOrderUnit.ne_zero_of_salient [Nontrivial E] {C : PointedCone R E} {u : E}
    (hC : (C : ConvexCone R E).Salient) (hu : IsOrderUnit C u) : u ≠ 0 := by
  rintro rfl
  have htop : C = ⊤ := (isOrderUnit_zero_iff C).mp hu
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  refine hC z ?_ hz ?_
  · simp [htop]
  · simp [htop]

/-- Upward stability of order units: if `u` is an order unit of `C` and `v - u ∈ C`, then `v` is
an order unit of `C`. -/
theorem IsOrderUnit.of_sub_mem {C : PointedCone R E} {u v : E}
    (hu : IsOrderUnit C u) (hvu : v - u ∈ C) : IsOrderUnit C v := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have hv : v = v - u + u := (sub_add_cancel v u).symm
    rw [hv]
    exact C.add_mem hvu hu.mem
  · obtain ⟨r, hr, hrx⟩ := hu.exists_nonneg_smul_sub_mem x
    refine ⟨r, hr, ?_⟩
    have hsub : r • v - x = r • (v - u) + (r • u - x) := by
      rw [smul_sub]
      abel
    rw [hsub]
    exact C.add_mem (C.smul_mem hr hvu) hrx

/-- Translating an order unit `u` of `C` by any cone element `w ∈ C` yields an order unit of
`C`. -/
theorem IsOrderUnit.add_mem {C : PointedCone R E} {u w : E}
    (hu : IsOrderUnit C u) (hw : w ∈ C) : IsOrderUnit C (u + w) :=
  hu.of_sub_mem (by simpa using hw)

/-- Rescaling an order unit `u` of `C` by a unit `c : Rˣ` with `0 ≤ (c : R)` and
`0 ≤ ((c⁻¹ : Rˣ) : R)` yields an order unit of `C`. -/
theorem IsOrderUnit.units_smul {C : PointedCone R E} {u : E} (hu : IsOrderUnit C u)
    {c : Rˣ} (hc : 0 ≤ (c : R)) (hcinv : 0 ≤ ((c⁻¹ : Rˣ) : R)) :
    IsOrderUnit C ((c : R) • u) := by
  refine ⟨C.smul_mem hc hu.mem, fun x ↦ ?_⟩
  obtain ⟨r, hr, hrx⟩ := hu.exists_nonneg_smul_sub_mem x
  refine ⟨r * ((c⁻¹ : Rˣ) : R), mul_nonneg hr hcinv, ?_⟩
  simpa [mul_smul, smul_smul, mul_assoc] using hrx

/-- Surjective linear pushforward of order units: if `f : E →ₗ[R] F` is surjective and maps `C`
into `D`, then `f` sends order units of `C` to order units of `D`. -/
theorem IsOrderUnit.map_of_surjective {C : PointedCone R E} {D : PointedCone R F} {u : E}
    (hu : IsOrderUnit C u) {f : E →ₗ[R] F} (hf : Function.Surjective f)
    (hCD : Set.MapsTo f C D) : IsOrderUnit D (f u) := by
  refine ⟨hCD hu.mem, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨r, hr, hrx⟩ := hu.exists_nonneg_smul_sub_mem x
  refine ⟨r, hr, ?_⟩
  have hmap : r • f u - f x = f (r • u - x) := by simp
  rw [hmap]
  exact hCD hrx

/-- Linear equivalences preserve and reflect order units. -/
@[simp]
theorem isOrderUnit_map_equiv_iff (e : E ≃ₗ[R] F) (C : PointedCone R E) (u : E) :
    IsOrderUnit (C.map (e : E →ₗ[R] F)) (e u) ↔ IsOrderUnit C u := by
  constructor
  · intro heu
    have hmap : Set.MapsTo (e.symm : F →ₗ[R] E) (C.map (e : E →ₗ[R] F)) C := by
      rintro _ ⟨z, hz, rfl⟩
      simpa using hz
    simpa using heu.map_of_surjective e.symm.surjective hmap
  · intro hu
    exact hu.map_of_surjective e.surjective fun z hz ↦ ⟨z, hz, rfl⟩

/-- Product characterization of order units: `(u, v)` is an order unit of `C.prod D` if and only
if `u` is an order unit of `C` and `v` is an order unit of `D`. -/
@[simp]
theorem isOrderUnit_prod_iff {C : PointedCone R E} {D : PointedCone R F} {p : E × F} :
    IsOrderUnit (C.prod D) p ↔ IsOrderUnit C p.1 ∧ IsOrderUnit D p.2 := by
  rcases p with ⟨u, v⟩
  constructor
  · intro huv
    refine ⟨?_, ?_⟩
    · exact huv.map_of_surjective Prod.fst_surjective
        (f := LinearMap.fst R E F) fun z hz ↦ hz.1
    · exact huv.map_of_surjective Prod.snd_surjective
        (f := LinearMap.snd R E F) fun z hz ↦ hz.2
  · rintro ⟨hu, hv⟩
    refine ⟨⟨hu.mem, hv.mem⟩, fun ⟨x, y⟩ ↦ ?_⟩
    obtain ⟨r₁, hr₁, h₁⟩ := hu.exists_nonneg_smul_sub_mem x
    obtain ⟨r₂, hr₂, h₂⟩ := hv.exists_nonneg_smul_sub_mem y
    refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_⟩
    rw [Submodule.mem_prod]
    refine ⟨?_, ?_⟩
    · dsimp
      have hx : (r₁ + r₂) • u - x = (r₁ • u - x) + r₂ • u := by
        rw [add_smul]
        abel
      rw [hx]
      exact C.add_mem h₁ (C.smul_mem hr₂ hu.mem)
    · dsimp
      have hy : (r₁ + r₂) • v - y = r₁ • v + (r₂ • v - y) := by
        rw [add_smul]
        abel
      rw [hy]
      exact D.add_mem (D.smul_mem hr₁ hv.mem) h₂

end OrderUnitOrderedRing

section OrderUnitStrictLinearOrder

variable {R E : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a linearly ordered strictly ordered ring, rescaling an order unit by a strictly positive
unit `c : Rˣ` yields an order unit. -/
theorem IsOrderUnit.units_smul_of_pos {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) {c : Rˣ} (hc : 0 < (c : R)) :
    IsOrderUnit C ((c : R) • u) := by
  have : NeZero (1 : R) := ⟨by
    intro h1
    have h0 : (c : R) = 0 := by rw [← mul_one (c : R), h1, mul_zero]
    exact hc.ne' h0⟩
  exact hu.units_smul hc.le (Units.inv_pos.mpr hc).le

end OrderUnitStrictLinearOrder

section OrderUnitLinearOrderedField

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a linearly ordered field, rescaling by a strictly positive scalar `c > 0` preserves and
reflects order units. -/
@[simp]
theorem isOrderUnit_smul_iff_of_pos {C : PointedCone R E} {c : R} (hc : 0 < c) {u : E} :
    IsOrderUnit C (c • u) ↔ IsOrderUnit C u := by
  let cu : Rˣ := Units.mk0 c hc.ne'
  constructor
  · intro hcu
    have hinv : 0 < ((cu⁻¹ : Rˣ) : R) := inv_pos.mpr hc
    simpa [cu, inv_smul_smul₀ hc.ne'] using hcu.units_smul_of_pos (c := cu⁻¹) hinv
  · intro hu
    exact hu.units_smul_of_pos (c := cu) hc

end OrderUnitLinearOrderedField

section OrderUnitCommOrderedRing

variable {R E : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a commutative ordered ring, the set of order units of a pointed cone `C` is convex. -/
theorem convex_setOf_isOrderUnit (C : PointedCone R E) :
    Convex R {u : E | IsOrderUnit C u} := by
  rw [convex_iff_add_mem]
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨C.add_mem (C.smul_mem ha hu₁.mem) (C.smul_mem hb hu₂.mem), fun x ↦ ?_⟩
  obtain ⟨r₁, hr₁, h₁⟩ := hu₁.exists_nonneg_smul_sub_mem x
  obtain ⟨r₂, hr₂, h₂⟩ := hu₂.exists_nonneg_smul_sub_mem x
  refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_⟩
  have h₁' : (r₁ + r₂) • u₁ - x ∈ C := by
    have heq : (r₁ + r₂) • u₁ - x = (r₁ • u₁ - x) + r₂ • u₁ := by
      rw [add_smul]
      abel
    rw [heq]
    exact C.add_mem h₁ (C.smul_mem hr₂ hu₁.mem)
  have h₂' : (r₁ + r₂) • u₂ - x ∈ C := by
    have heq : (r₁ + r₂) • u₂ - x = r₁ • u₂ + (r₂ • u₂ - x) := by
      rw [add_smul]
      abel
    rw [heq]
    exact C.add_mem (C.smul_mem hr₁ hu₂.mem) h₂
  have hcomb :
      (r₁ + r₂) • (a • u₁ + b • u₂) - x =
        a • ((r₁ + r₂) • u₁ - x) + b • ((r₁ + r₂) • u₂ - x) := by
    rw [smul_add, smul_sub, smul_sub, smul_comm (r₁ + r₂) a, smul_comm (r₁ + r₂) b]
    have hx : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [hx]
    abel
  rw [hcomb]
  exact C.add_mem (C.smul_mem ha h₁') (C.smul_mem hb h₂')

end OrderUnitCommOrderedRing

section ArchimedeanOrderedRing

variable {R E F : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- A pointed cone `C` in an `R`-module `E` is Archimedean if whenever `y ∈ C` and
`n • x + y ∈ C` for every `n : ℕ`, one has `x ∈ C`. -/
@[expose] def IsArchimedean (C : PointedCone R E) : Prop :=
  ∀ ⦃x y : E⦄, y ∈ C → (∀ n : ℕ, n • x + y ∈ C) → x ∈ C

/-- Definitional equality for `PaperLib.PointedCone.IsArchimedean`. -/
lemma isArchimedean_def (C : PointedCone R E) :
    IsArchimedean C = ∀ ⦃x y : E⦄, y ∈ C → (∀ n : ℕ, n • x + y ∈ C) → x ∈ C :=
  rfl

/-- Unfolding equivalence for `PaperLib.PointedCone.IsArchimedean`. -/
@[grind =]
lemma isArchimedean_iff (C : PointedCone R E) :
    IsArchimedean C ↔ ∀ ⦃x y : E⦄, y ∈ C → (∀ n : ℕ, n • x + y ∈ C) → x ∈ C :=
  Iff.rfl

/-- Every `R`-submodule `S` of `E`, viewed as a pointed cone via `PointedCone.ofSubmodule`, is
Archimedean. -/
@[simp]
theorem isArchimedean_ofSubmodule (S : Submodule R E) :
    IsArchimedean (_root_.PointedCone.ofSubmodule S) := by
  intro x y hy hxy
  have h1 : x + y ∈ S := by simpa using hxy 1
  simpa using S.sub_mem h1 hy

/-- The bottom pointed cone `⊥` is Archimedean. -/
@[simp]
theorem isArchimedean_bot : IsArchimedean (⊥ : PointedCone R E) :=
  isArchimedean_ofSubmodule (⊥ : Submodule R E)

/-- The top pointed cone `⊤` is Archimedean. -/
@[simp]
theorem isArchimedean_top : IsArchimedean (⊤ : PointedCone R E) :=
  isArchimedean_ofSubmodule (⊤ : Submodule R E)

/-- Preimages of Archimedean pointed cones along `R`-linear maps are Archimedean. -/
theorem IsArchimedean.comap {D : PointedCone R F} (hD : IsArchimedean D) (f : E →ₗ[R] F) :
    IsArchimedean (D.comap f) := by
  intro x y hy hxy
  exact hD hy fun n ↦ by simpa using hxy n

/-- Linear equivalences preserve and reflect the Archimedean property of pointed cones. -/
@[simp]
theorem isArchimedean_map_equiv_iff (e : E ≃ₗ[R] F) (C : PointedCone R E) :
    IsArchimedean (C.map (e : E →ₗ[R] F)) ↔ IsArchimedean C := by
  constructor
  · intro he
    have hC : C = (C.map (e : E →ₗ[R] F)).comap (e : E →ₗ[R] F) := by
      ext x
      simp
    rw [hC]
    exact he.comap (e : E →ₗ[R] F)
  · intro hC
    have hmap : C.map (e : E →ₗ[R] F) = C.comap (e.symm : F →ₗ[R] E) := by
      ext y
      simp only [_root_.PointedCone.mem_map, _root_.PointedCone.mem_comap, LinearEquiv.coe_coe]
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
    rw [hmap]
    exact hC.comap (e.symm : F →ₗ[R] E)

/-- Binary intersections of Archimedean pointed cones are Archimedean. -/
theorem IsArchimedean.inf {C₁ C₂ : PointedCone R E}
    (h₁ : IsArchimedean C₁) (h₂ : IsArchimedean C₂) : IsArchimedean (C₁ ⊓ C₂) :=
  fun _ _ hy hxy ↦ ⟨h₁ hy.1 fun n ↦ (hxy n).1, h₂ hy.2 fun n ↦ (hxy n).2⟩

/-- Arbitrary indexed infima of Archimedean pointed cones are Archimedean. -/
theorem isArchimedean_iInf {ι : Sort*} {C : ι → PointedCone R E}
    (hC : ∀ i, IsArchimedean (C i)) : IsArchimedean (⨅ i, C i) := by
  intro x y hy hxy
  rw [Submodule.mem_iInf] at hy ⊢
  intro i
  exact hC i (hy i) fun n ↦ (Submodule.mem_iInf _).mp (hxy n) i

/-- Arbitrary `Set`-indexed infima of Archimedean pointed cones are Archimedean. -/
theorem isArchimedean_sInf {s : Set (PointedCone R E)}
    (hs : ∀ C ∈ s, IsArchimedean C) : IsArchimedean (sInf s) := by
  rw [sInf_eq_iInf]
  exact isArchimedean_iInf fun C ↦ isArchimedean_iInf fun hC ↦ hs C hC

/-- Products of Archimedean pointed cones are Archimedean. -/
theorem IsArchimedean.prod {C : PointedCone R E} {D : PointedCone R F}
    (hC : IsArchimedean C) (hD : IsArchimedean D) : IsArchimedean (C.prod D) :=
  fun _ _ hy hxy ↦ ⟨hC hy.1 fun n ↦ (hxy n).1, hD hy.2 fun n ↦ (hxy n).2⟩

/-- A product pointed cone `C.prod D` is Archimedean if and only if both `C` and `D` are
Archimedean. -/
@[simp]
theorem isArchimedean_prod_iff {C : PointedCone R E} {D : PointedCone R F} :
    IsArchimedean (C.prod D) ↔ IsArchimedean C ∧ IsArchimedean D := by
  constructor
  · intro hCD
    have hC : C = _root_.PointedCone.comap (LinearMap.inl R E F) (C.prod D) := by
      ext x
      simp
    have hD : D = _root_.PointedCone.comap (LinearMap.inr R E F) (C.prod D) := by
      ext y
      simp
    exact ⟨hC ▸ hCD.comap (LinearMap.inl R E F), hD ▸ hCD.comap (LinearMap.inr R E F)⟩
  · rintro ⟨hC, hD⟩
    exact hC.prod hD

end ArchimedeanOrderedRing

section ArchimedeanPositiveCone

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [Archimedean R]

/-- Over an Archimedean linearly ordered ring `R`, the standard positive cone
`PointedCone.positive R R` is Archimedean. -/
@[simp]
theorem isArchimedean_positive : IsArchimedean (_root_.PointedCone.positive R R) := by
  intro x y _ hxy
  rw [_root_.PointedCone.mem_positive]
  by_contra hx
  have hneg : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
  obtain ⟨n, hn⟩ := Archimedean.arch y hneg
  have h1 : 0 ≤ (n + 1) • x + y :=
    (_root_.PointedCone.mem_positive (R := R) (E := R)).mp (hxy (n + 1))
  have h2 : n • (-x) < (n + 1) • (-x) := by
    rw [succ_nsmul]
    exact lt_add_of_pos_right _ hneg
  have h3 : y < (n + 1) • (-x) := hn.trans_lt h2
  have h4 : (n + 1) • x + y < 0 := by
    have hsum : (n + 1) • x + y < (n + 1) • x + (n + 1) • (-x) :=
      add_lt_add_right h3 ((n + 1) • x)
    simpa [smul_neg] using hsum
  exact h4.not_ge h1

end ArchimedeanPositiveCone

section ForwardRayPerturbation

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Unconditional forward ray perturbation: adding any positive scalar multiple `ε • u` of a cone
element `u ∈ C` to `x ∈ C` remains in `C`. -/
theorem add_pos_smul_mem_of_mem {C : PointedCone R E} {x u : E}
    (hx : x ∈ C) (hu : u ∈ C) {ε : R} (hε : 0 < ε) : x + ε • u ∈ C :=
  C.add_mem hx (C.smul_mem hε.le hu)

end ForwardRayPerturbation

section PaulsenTomfordeCriterion

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup E] [Module R E]

/-- Infinitesimal perturbation criterion (Paulsen–Tomforde): over an Archimedean linearly ordered
field `R`, given an order unit `u` of `C`, `C` is Archimedean if and only if every `x ∈ E`
satisfying `x + ε • u ∈ C` for all `ε > 0` belongs to `C`. -/
theorem isArchimedean_iff_forall_pos_smul_mem {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) :
    IsArchimedean C ↔ ∀ x : E, (∀ ε : R, 0 < ε → x + ε • u ∈ C) → x ∈ C := by
  constructor
  · intro hC x hx
    refine hC hu.mem fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hu.mem
    · have hnR : (0 : R) < (n : R) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hinv : (0 : R) < (n : R)⁻¹ := inv_pos.mpr hnR
      have hmem : (n : R) • (x + (n : R)⁻¹ • u) ∈ C := C.smul_mem hnR.le (hx _ hinv)
      simpa [smul_add, smul_inv_smul₀ hnR.ne', Nat.cast_smul_eq_nsmul] using hmem
  · intro hcrit x y hy hxy
    refine hcrit x fun ε hε ↦ ?_
    obtain ⟨r, hr, hru⟩ := hu.exists_nonneg_smul_sub_mem y
    obtain ⟨m, hm⟩ := Archimedean.arch r hε
    let k : ℕ := m + 1
    have hk_pos : (0 : R) < (k : R) :=
      Nat.cast_pos.mpr (Nat.succ_pos m)
    have hrk : r ≤ (k : R) * ε := by
      have hm' : r ≤ (m : R) * ε := by simpa [nsmul_eq_mul] using hm
      have hmk : (m : R) * ε ≤ (k : R) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε.le
        have hle : m ≤ k := Nat.le_succ m
        exact Nat.mono_cast hle
      exact hm'.trans hmk
    have hdiv : (k : R)⁻¹ * r ≤ ε := by
      rw [inv_mul_le_iff₀ hk_pos]
      exact hrk
    have hsum : (k : R) • x + r • u ∈ C := by
      have heq : (k : R) • x + r • u = (k • x + y) + (r • u - y) := by
        rw [Nat.cast_smul_eq_nsmul]
        abel
      rw [heq]
      exact C.add_mem (hxy k) hru
    have hscaled : x + ((k : R)⁻¹ * r) • u ∈ C := by
      have hmem := C.smul_mem (inv_pos.mpr hk_pos).le hsum
      simpa [smul_add, inv_smul_smul₀ hk_pos.ne', smul_smul] using hmem
    have hdiff : (ε - (k : R)⁻¹ * r) • u ∈ C :=
      C.smul_mem (sub_nonneg.mpr hdiv) hu.mem
    have hfinal : x + ε • u = (x + ((k : R)⁻¹ * r) • u) + (ε - (k : R)⁻¹ * r) • u := by
      rw [sub_smul]
      abel
    rw [hfinal]
    exact C.add_mem hscaled hdiff

/-- Ray-closure membership equivalence for Archimedean cones with an order unit `u`: `x ∈ C` if
and only if `x + ε • u ∈ C` for every `ε > 0`. -/
theorem IsArchimedean.mem_iff_forall_pos_smul_mem {C : PointedCone R E} {u : E}
    (hC : IsArchimedean C) (hu : IsOrderUnit C u) {x : E} :
    x ∈ C ↔ ∀ ε : R, 0 < ε → x + ε • u ∈ C :=
  ⟨fun hx _ hε ↦ add_pos_smul_mem_of_mem hx hu.mem hε,
    (isArchimedean_iff_forall_pos_smul_mem hu).mp hC x⟩

/-- Lineality kernel identity: for an Archimedean pointed cone `C` with order unit `u`, an element
`x ∈ E` lies in every infinitesimal symmetric `u`-interval (`ε • u - x ∈ C` and `ε • u + x ∈ C`
for all `ε > 0`) if and only if `x ∈ C.lineal`. -/
theorem IsArchimedean.forall_pos_smul_sub_and_add_mem_iff_mem_lineal {C : PointedCone R E}
    {u : E} (hC : IsArchimedean C) (hu : IsOrderUnit C u) {x : E} :
    (∀ ε : R, 0 < ε → ε • u - x ∈ C ∧ ε • u + x ∈ C) ↔ x ∈ C.lineal := by
  rw [_root_.PointedCone.mem_lineal]
  constructor
  · intro hx
    have hpos : x ∈ C :=
      (hC.mem_iff_forall_pos_smul_mem hu).mpr fun ε hε ↦ by
        simpa [add_comm] using (hx ε hε).2
    have hneg : -x ∈ C :=
      (hC.mem_iff_forall_pos_smul_mem hu).mpr fun ε hε ↦ by
        simpa [sub_eq_neg_add] using (hx ε hε).1
    exact ⟨hpos, hneg⟩
  · rintro ⟨hx, hnx⟩ ε hε
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_neg_add] using add_pos_smul_mem_of_mem hnx hu.mem hε
    · simpa [add_comm] using add_pos_smul_mem_of_mem hx hu.mem hε

/-- For a salient Archimedean pointed cone `C` with order unit `u`, an element `x ∈ E` lies in
every infinitesimal symmetric `u`-interval if and only if `x = 0`. -/
theorem IsArchimedean.forall_pos_smul_sub_and_add_mem_iff_eq_zero {C : PointedCone R E}
    {u : E} (hC : IsArchimedean C) (hsal : (C : ConvexCone R E).Salient) (hu : IsOrderUnit C u)
    {x : E} :
    (∀ ε : R, 0 < ε → ε • u - x ∈ C ∧ ε • u + x ∈ C) ↔ x = 0 := by
  rw [hC.forall_pos_smul_sub_and_add_mem_iff_mem_lineal hu, _root_.PointedCone.mem_lineal]
  constructor
  · rintro ⟨hx, hnx⟩
    by_contra hne
    exact hsal x hx hne hnx
  · rintro rfl
    exact ⟨C.zero_mem, by simp⟩

end PaulsenTomfordeCriterion

section ConcreteWitnessesRat

/-- On `ℚ × ℚ`, `(1, 1)` is an order unit of the standard quadrant cone
`(PointedCone.positive ℚ ℚ).prod (PointedCone.positive ℚ ℚ)`. -/
theorem isOrderUnit_prod_positive_rat_one_one :
    IsOrderUnit ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ))
      ((1 : ℚ), (1 : ℚ)) := by
  rw [isOrderUnit_prod_iff]
  have h1 : IsOrderUnit (_root_.PointedCone.positive ℚ ℚ) (1 : ℚ) := by
    refine ⟨by simp, fun x ↦ ⟨max x 0, le_max_right x 0, ?_⟩⟩
    simp only [_root_.PointedCone.mem_positive, smul_eq_mul, mul_one, sub_nonneg]
    exact le_max_left x 0
  exact ⟨h1, h1⟩

/-- The boundary vector `(1, 0)` belongs to the standard quadrant cone on `ℚ × ℚ`. -/
theorem mem_prod_positive_rat_one_zero :
    ((1 : ℚ), (0 : ℚ)) ∈
      (_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ) := by
  simp

/-- The boundary vector `(1, 0)` in `ℚ × ℚ` is nonzero. -/
theorem one_zero_ne_zero_rat : ((1 : ℚ), (0 : ℚ)) ≠ 0 := by
  simp

/-- On `ℚ × ℚ`, the boundary vector `(1, 0)` is not an order unit of the standard quadrant cone. -/
theorem not_isOrderUnit_prod_positive_rat_one_zero :
    ¬ IsOrderUnit ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ))
        ((1 : ℚ), (0 : ℚ)) := by
  rw [isOrderUnit_prod_iff]
  rintro ⟨_, h0⟩
  have htop : _root_.PointedCone.positive ℚ ℚ = ⊤ := (isOrderUnit_zero_iff _).mp h0
  have hneg : (-1 : ℚ) ∈ _root_.PointedCone.positive ℚ ℚ := by simp [htop]
  norm_num at hneg

/-- The standard quadrant cone on `ℚ × ℚ` is Archimedean. -/
theorem isArchimedean_prod_positive_rat :
    IsArchimedean ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ)) :=
  isArchimedean_positive.prod isArchimedean_positive

/-- The standard quadrant cone on `ℚ × ℚ` is salient. -/
theorem salient_prod_positive_rat :
    (((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ) :
        PointedCone ℚ (ℚ × ℚ)) :
      ConvexCone ℚ (ℚ × ℚ)).Salient :=
  ConvexCone.Salient.prod ConvexCone.salient_positive ConvexCone.salient_positive

/-- The lexicographic pointed cone `{(x₁, x₂) ∈ ℚ × ℚ | 0 < x₁ ∨ (x₁ = 0 ∧ 0 ≤ x₂)}` on
`ℚ × ℚ`. -/
@[expose] def lexCone : PointedCone ℚ (ℚ × ℚ) where
  carrier := {p : ℚ × ℚ | 0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2)}
  zero_mem' := Or.inr ⟨rfl, le_rfl⟩
  add_mem' {p q} hp hq := by
    change 0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2) at hp
    change 0 < q.1 ∨ (q.1 = 0 ∧ 0 ≤ q.2) at hq
    change 0 < (p + q).1 ∨ ((p + q).1 = 0 ∧ 0 ≤ (p + q).2)
    simp only [Prod.fst_add, Prod.snd_add]
    rcases hp with hp₁ | ⟨hp₁0, hp₂⟩
    · rcases hq with hq₁ | ⟨hq₁0, _⟩
      · exact Or.inl (add_pos hp₁ hq₁)
      · exact Or.inl (by linarith)
    · rcases hq with hq₁ | ⟨hq₁0, hq₂⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, add_nonneg hp₂ hq₂⟩
  smul_mem' c {p} hp := by
    change 0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2) at hp
    change 0 < (c • p).1 ∨ ((c • p).1 = 0 ∧ 0 ≤ (c • p).2)
    have hc : (0 : ℚ) ≤ (c : ℚ) := c.2
    have hfst : (c • p).1 = (c : ℚ) * p.1 := rfl
    have hsnd : (c • p).2 = (c : ℚ) * p.2 := rfl
    rw [hfst, hsnd]
    rcases eq_or_lt_of_le hc with hc0 | hc_pos
    · exact Or.inr ⟨by simp [← hc0], by simp [← hc0]⟩
    · rcases hp with hp₁ | ⟨hp₁0, hp₂⟩
      · exact Or.inl (mul_pos hc_pos hp₁)
      · exact Or.inr ⟨by simp [hp₁0], mul_nonneg hc_pos.le hp₂⟩

/-- Definitional equality for membership in `PaperLib.PointedCone.lexCone`. -/
lemma mem_lexCone_def (p : ℚ × ℚ) :
    (p ∈ lexCone) = (0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2)) :=
  rfl

/-- Membership characterization for `PaperLib.PointedCone.lexCone`: a pair `(x₁, x₂) ∈ ℚ × ℚ`
lies in `lexCone` if and only if `0 < x₁` or `x₁ = 0 ∧ 0 ≤ x₂`. -/
@[simp, grind =]
lemma mem_lexCone {p : ℚ × ℚ} :
    p ∈ lexCone ↔ 0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2) :=
  Iff.rfl

/-- The lexicographic cone `PaperLib.PointedCone.lexCone` on `ℚ × ℚ` is salient. -/
theorem salient_lexCone : (lexCone : ConvexCone ℚ (ℚ × ℚ)).Salient := by
  rintro ⟨x₁, x₂⟩ hx hne hnx
  simp only [_root_.PointedCone.mem_toConvexCone, mem_lexCone, Prod.fst_neg,
    Prod.snd_neg] at hx hnx
  rcases hx with hx₁ | ⟨hx₁0, hx₂⟩
  · rcases hnx with hnx₁ | ⟨hnx₁, _⟩
    · linarith
    · linarith
  · rcases hnx with hnx₁ | ⟨_, hnx₂⟩
    · linarith
    · have hx₂0 : x₂ = 0 := by linarith
      exact hne (Prod.ext hx₁0 hx₂0)

/-- The vector `(1, 0)` is an order unit of `PaperLib.PointedCone.lexCone` on `ℚ × ℚ`. -/
theorem isOrderUnit_lexCone_one_zero : IsOrderUnit lexCone ((1 : ℚ), (0 : ℚ)) := by
  refine ⟨by simp, fun ⟨x₁, x₂⟩ ↦ ?_⟩
  refine ⟨max x₁ 0 + 1, by positivity, ?_⟩
  rw [mem_lexCone]
  left
  simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, mul_one]
  linarith [le_max_left x₁ 0]

/-- The lexicographic cone `PaperLib.PointedCone.lexCone` on `ℚ × ℚ` is not Archimedean,
witnessed by `x = (0, -1)` and `y = (1, 0)`. -/
theorem not_isArchimedean_lexCone : ¬ IsArchimedean lexCone := by
  intro harch
  have hy : ((1 : ℚ), (0 : ℚ)) ∈ lexCone := by simp
  have hn : ∀ n : ℕ, n • ((0 : ℚ), (-1 : ℚ)) + ((1 : ℚ), (0 : ℚ)) ∈ lexCone := by
    intro n
    rw [mem_lexCone]
    left
    simp
  have hx : ((0 : ℚ), (-1 : ℚ)) ∈ lexCone := harch hy hn
  rw [mem_lexCone] at hx
  norm_num at hx

end ConcreteWitnessesRat

end PaperLib.PointedCone
