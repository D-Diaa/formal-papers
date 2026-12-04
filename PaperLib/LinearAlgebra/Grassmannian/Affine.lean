module

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Affine Grassmannians and Affine Coset Projections

This module develops the affine Grassmannian $\mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ of
$k$-dimensional affine subspaces of an affine space $P$ modeled on a $K$-vector space $V$ over a
division ring $K$, together with affine coset projections $\pi_U^*(x) = x +_P U$:

- The predicate `AffineSubspace.IsAffinePlane` characterizing nonempty affine subspaces whose
  direction submodule is finite-dimensional of rank $k$ (`Submodule.IsGrassmannianSubspace`).
- The affine Grassmannian `AffineGrassmannian K k P`, equipped with `SetLike`, `CoeOut`, `@[ext]`
  extensionality, the direction projection `AffineGrassmannian.direction : Grassmannian K k V`,
  basepoint construction `AffineGrassmannian.mk'`, functorial pushforward along injective affine
  maps (`AffineGrassmannian.map`, `AffineGrassmannian.mapEquiv`), products of affine planes
  (`AffineGrassmannian.prod`), parallelism (`AffineGrassmannian.Parallel`), finiteness over finite
  division rings, and prime-power point counts.
- Coset projection maps `AffineSubspace.cosetMap` and `Grassmannian.cosetMap`, coset images
  `AffineSubspace.cosetImage` and `Grassmannian.cosetImage`, fiber cardinality bounds, and exact
  coset-image cardinality formulas for affine subspaces and linear submodules over finite division
  rings.

## Main declarations

- `AffineSubspace.IsAffinePlane`, `AffineSubspace.isAffinePlane_def`,
  `AffineSubspace.isAffinePlane_iff`, `AffineSubspace.isAffinePlane_singleton`,
  `AffineSubspace.not_isAffinePlane_bot`, `AffineSubspace.isAffinePlane_mk'`.
- `LinearAlgebra.AffineGrassmannian`, `LinearAlgebra.AffineGrassmannian.subspace`,
  `LinearAlgebra.AffineGrassmannian.direction`, `LinearAlgebra.AffineGrassmannian.mk'`,
  `LinearAlgebra.AffineGrassmannian.ofPoint`, `LinearAlgebra.AffineGrassmannian.ofFinrankEq`,
  `LinearAlgebra.AffineGrassmannian.toAffineSubspace`, `LinearAlgebra.AffineGrassmannian.map`,
  `LinearAlgebra.AffineGrassmannian.mapEquiv`, `LinearAlgebra.AffineGrassmannian.prod`,
  `LinearAlgebra.AffineGrassmannian.Parallel`,
  `LinearAlgebra.AffineGrassmannian.parallel_iff_direction_eq`,
  `LinearAlgebra.AffineGrassmannian.natCard_carrier_eq_pow`,
  `LinearAlgebra.AffineGrassmannian.ncard_carrier_eq_pow`.
- `AffineSubspace.cosetMap`, `AffineSubspace.cosetImage`,
  `AffineSubspace.ncard_le_ncard_cosetImage_mul_pow`,
  `AffineSubspace.ncard_cosetImage_of_affineSubspace`,
  `AffineSubspace.ncard_cosetImage_submodule`.
- `Grassmannian.cosetMap`, `Grassmannian.cosetImage`, `Grassmannian.ncard_cosetImage_eq`,
  `Grassmannian.ncard_cosetImage_submodule`,
  `Grassmannian.ncard_cosetImage_of_affineSubspace`,
  `Grassmannian.ncard_cosetImage_submodule_le_iff`.
-/

@[expose] public section

section IsAffinePlaneSection

namespace AffineSubspace

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- An affine subspace $s \subseteq P$ over a division ring $K$ is a $k$-dimensional affine plane
if it is nonempty and its direction submodule `s.direction` is finite-dimensional of rank $k$. -/
def IsAffinePlane (k : ℕ) (s : AffineSubspace K P) : Prop :=
  (s : Set P).Nonempty ∧ s.direction.IsGrassmannianSubspace k

/-- Definitional unfolding of `AffineSubspace.IsAffinePlane`. -/
theorem isAffinePlane_def (k : ℕ) (s : AffineSubspace K P) :
    s.IsAffinePlane k ↔ (s : Set P).Nonempty ∧ s.direction.IsGrassmannianSubspace k :=
  Iff.rfl

/-- Characterization of `AffineSubspace.IsAffinePlane`. -/
@[simp, grind =]
theorem isAffinePlane_iff (k : ℕ) (s : AffineSubspace K P) :
    s.IsAffinePlane k ↔ (s : Set P).Nonempty ∧ s.direction.IsGrassmannianSubspace k :=
  Iff.rfl

/-- An affine plane $s$ of dimension $k$ is nonempty. -/
theorem IsAffinePlane.nonempty {k : ℕ} {s : AffineSubspace K P} (hs : s.IsAffinePlane k) :
    (s : Set P).Nonempty :=
  hs.1

/-- The direction of a $k$-dimensional affine plane is finite-dimensional over $K$. -/
theorem IsAffinePlane.finiteDimensional_direction {k : ℕ} {s : AffineSubspace K P}
    (hs : s.IsAffinePlane k) : FiniteDimensional K s.direction :=
  hs.2.1

/-- The direction of a $k$-dimensional affine plane has rank (`Module.finrank`) equal to $k$. -/
theorem IsAffinePlane.finrank_direction {k : ℕ} {s : AffineSubspace K P}
    (hs : s.IsAffinePlane k) : Module.finrank K s.direction = k :=
  hs.2.2

/-- Every singleton `{p}` is a $0$-dimensional affine plane in $P$. -/
theorem isAffinePlane_singleton (p : P) :
    ({p} : AffineSubspace K P).IsAffinePlane 0 :=
  ⟨⟨p, mem_singleton p⟩, by
    rw [direction_singleton]
    exact Submodule.isGrassmannianSubspace_bot K V⟩

/-- The empty affine subspace $\bot$ is not an affine plane of any dimension $k$. -/
theorem not_isAffinePlane_bot (k : ℕ) :
    ¬ (⊥ : AffineSubspace K P).IsAffinePlane k := by
  intro h
  simpa using h.1

/-- For any point $p \in P$ and submodule $U \le V$, `AffineSubspace.mk' p U` is a
$k$-dimensional affine plane if and only if $U$ is a $k$-dimensional Grassmannian subspace. -/
theorem isAffinePlane_mk' (k : ℕ) (p : P) (U : Submodule K V) :
    (mk' p U).IsAffinePlane k ↔ U.IsGrassmannianSubspace k := by
  simp [isAffinePlane_iff, mk'_nonempty]

/-- For a submodule $U \le V$, its coercion `U.toAffineSubspace` is a $k$-dimensional affine
plane if and only if $U$ is a $k$-dimensional Grassmannian subspace. -/
theorem isAffinePlane_toAffineSubspace (k : ℕ) (U : Submodule K V) :
    U.toAffineSubspace.IsAffinePlane k ↔ U.IsGrassmannianSubspace k := by
  simp [isAffinePlane_iff]

end AffineSubspace

end IsAffinePlaneSection

section PlaneWitnesses

/-- Non-vacuity witness: over any division ring $K$, $K^2$ admits a $1$-dimensional affine
plane. -/
theorem AffineSubspace.exists_isAffinePlane (K : Type*) [DivisionRing K] :
    ∃ s : AffineSubspace K (Fin 2 → K), s.IsAffinePlane 1 :=
  ⟨(Submodule.span K {(Pi.single 0 (1 : K) : Fin 2 → K)}).toAffineSubspace,
    (AffineSubspace.isAffinePlane_toAffineSubspace 1 _).mpr
      (Submodule.isGrassmannianSubspace_span_single_fin_two K 0)⟩

/-- Non-tautology witness: over any division ring $K$, $K^2$ admits an affine subspace ($\bot$)
that is not a $1$-dimensional affine plane. -/
theorem AffineSubspace.exists_not_isAffinePlane (K : Type*) [DivisionRing K] :
    ∃ s : AffineSubspace K (Fin 2 → K), ¬ s.IsAffinePlane 1 :=
  ⟨⊥, AffineSubspace.not_isAffinePlane_bot 1⟩

end PlaneWitnesses

section AffineGrassmannianCore

namespace LinearAlgebra

/-- The affine Grassmannian $\mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ of nonempty $k$-dimensional
affine planes in an affine space $P$ over a division ring $K$. -/
def AffineGrassmannian (K : Type*) [DivisionRing K] (k : ℕ) {V : Type*} (P : Type*)
    [AddCommGroup V] [Module K V] [AddTorsor V P] : Type _ :=
  {s : AffineSubspace K P // s.IsAffinePlane k}

namespace AffineGrassmannian

section DivisionRing

variable {K V P : Type*} [DivisionRing K] {k : ℕ} [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The underlying `AffineSubspace` of a point $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$. -/
def subspace (A : AffineGrassmannian K k P) : AffineSubspace K P :=
  A.1

/-- Definitional unfolding of `AffineGrassmannian.subspace`. -/
theorem subspace_def (A : AffineGrassmannian K k P) :
    A.subspace = A.1 :=
  rfl

/-- `SetLike` instance identifying $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ with the carrier
set of `A.subspace` in $P$. -/
instance instSetLike : SetLike (AffineGrassmannian K k P) P where
  coe A := A.subspace
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Coercion from `AffineGrassmannian` to `AffineSubspace`. -/
instance instCoeAffineSubspace : CoeOut (AffineGrassmannian K k P) (AffineSubspace K P) where
  coe := AffineGrassmannian.subspace

/-- Extensionality for `AffineGrassmannian`: two affine planes are equal if their underlying
affine subspaces are equal. -/
@[ext]
theorem ext {A₁ A₂ : AffineGrassmannian K k P} (h : A₁.subspace = A₂.subspace) :
    A₁ = A₂ :=
  Subtype.ext h

/-- Coercing `A.subspace` to a `Set` agrees with coercing `A` to a `Set`. -/
@[simp]
theorem coe_subspace (A : AffineGrassmannian K k P) :
    (A.subspace : Set P) = ↑A :=
  rfl

/-- Membership in `A.subspace` is equivalent to membership in `A`. -/
@[simp, grind =]
theorem mem_subspace_iff {A : AffineGrassmannian K k P} {p : P} :
    p ∈ A.subspace ↔ p ∈ A :=
  Iff.rfl

/-- The projection `AffineGrassmannian.subspace` is injective. -/
theorem subspace_injective :
    Function.Injective (AffineGrassmannian.subspace :
      AffineGrassmannian K k P → AffineSubspace K P) :=
  fun _ _ ↦ AffineGrassmannian.ext

/-- Two points of `AffineGrassmannian` are equal if and only if their underlying affine
subspaces are equal. -/
@[simp]
theorem subspace_inj {A₁ A₂ : AffineGrassmannian K k P} :
    A₁.subspace = A₂.subspace ↔ A₁ = A₂ :=
  subspace_injective.eq_iff

/-- Every point $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ is nonempty as a subset of $P$. -/
theorem nonempty (A : AffineGrassmannian K k P) :
    (A : Set P).Nonempty :=
  A.2.nonempty

/-- Every point $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ has a finite-dimensional direction
submodule. -/
instance instFiniteDimensionalDirection (A : AffineGrassmannian K k P) :
    FiniteDimensional K A.subspace.direction :=
  A.2.finiteDimensional_direction

/-- The rank (`Module.finrank`) of the direction of $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$
equals $k$. -/
@[simp]
theorem finrank_direction (A : AffineGrassmannian K k P) :
    Module.finrank K A.subspace.direction = k :=
  A.2.finrank_direction

/-- The direction of $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ as a point in the linear
Grassmannian `Grassmannian K k V`. -/
def direction (A : AffineGrassmannian K k P) : Grassmannian K k V :=
  ⟨A.subspace.direction, A.2.2⟩

/-- Definitional unfolding of `AffineGrassmannian.direction`. -/
theorem direction_def (A : AffineGrassmannian K k P) :
    A.direction = ⟨A.subspace.direction, A.2.2⟩ :=
  rfl

/-- The underlying submodule of `A.direction` is `A.subspace.direction`. -/
@[simp, grind =]
theorem direction_submodule (A : AffineGrassmannian K k P) :
    A.direction.submodule = A.subspace.direction :=
  rfl

/-- Construct a $k$-dimensional affine plane passing through $p \in P$ with direction
$U \in \mathrm{Gr}_K(k, V)$. -/
def mk' (p : P) (U : Grassmannian K k V) : AffineGrassmannian K k P :=
  ⟨AffineSubspace.mk' p U.submodule,
    (AffineSubspace.isAffinePlane_mk' k p U.submodule).mpr U.2⟩

/-- Definitional unfolding of `AffineGrassmannian.mk'`. -/
theorem mk'_def (p : P) (U : Grassmannian K k V) :
    (mk' p U).subspace = AffineSubspace.mk' p U.submodule :=
  rfl

/-- The underlying affine subspace of `mk' p U` is `AffineSubspace.mk' p U.submodule`. -/
@[simp]
theorem subspace_mk' (p : P) (U : Grassmannian K k V) :
    (mk' p U).subspace = AffineSubspace.mk' p U.submodule :=
  rfl

/-- A point $q \in P$ lies in `mk' p U` if and only if $q -ᵥ p \in U$. -/
@[simp, grind =]
theorem mem_mk'_iff {p q : P} {U : Grassmannian K k V} :
    q ∈ mk' p U ↔ q -ᵥ p ∈ U :=
  Iff.rfl

/-- The basepoint $p$ belongs to `mk' p U`. -/
theorem self_mem_mk' (p : P) (U : Grassmannian K k V) : p ∈ mk' p U := by
  rw [mem_mk'_iff, vsub_self]
  exact U.submodule.zero_mem

/-- The direction of `mk' p U` equals `U`. -/
@[simp, grind =]
theorem direction_mk' (p : P) (U : Grassmannian K k V) :
    (mk' p U).direction = U :=
  Grassmannian.ext (AffineSubspace.direction_mk' p U.submodule)

/-- Two affine planes `mk' p U` and `mk' q U` with the same direction are equal if and only if
$p -ᵥ q \in U$. -/
@[simp]
theorem mk'_eq_mk'_iff {p q : P} {U : Grassmannian K k V} :
    mk' p U = mk' q U ↔ p -ᵥ q ∈ U := by
  rw [← subspace_inj, subspace_mk', subspace_mk', AffineSubspace.mk'_eq_mk'_iff]
  rfl

/-- Reconstructing an affine plane from any of its points and its direction recovers the plane. -/
@[simp]
theorem mk'_direction {A : AffineGrassmannian K k P} {p : P} (hp : p ∈ A) :
    mk' p A.direction = A :=
  ext (AffineSubspace.mk'_eq hp)

/-- View a single point $p \in P$ as a $0$-dimensional affine plane `{p}`. -/
def ofPoint (p : P) : AffineGrassmannian K 0 P :=
  ⟨{p}, AffineSubspace.isAffinePlane_singleton p⟩

/-- The underlying affine subspace of `ofPoint p` is `{p}`. -/
@[simp]
theorem subspace_ofPoint (p : P) :
    (ofPoint (K := K) p).subspace = ({p} : AffineSubspace K P) :=
  rfl

/-- Membership in `ofPoint p` holds if and only if the point equals $p$. -/
@[simp, grind =]
theorem mem_ofPoint_iff {p q : P} : q ∈ (ofPoint p : AffineGrassmannian K 0 P) ↔ q = p :=
  AffineSubspace.mem_singleton_iff q p

/-- When $\dim_K V = k$, the whole affine space $\top$ is a point of `AffineGrassmannian K k P`. -/
def ofFinrankEq [FiniteDimensional K V] (h : Module.finrank K V = k) :
    AffineGrassmannian K k P :=
  ⟨⊤, Set.univ_nonempty, by
    rw [AffineSubspace.direction_top]
    exact ⟨inferInstance, (finrank_top K V).trans h⟩⟩

/-- The underlying affine subspace of `ofFinrankEq h` is $\top$. -/
@[simp]
theorem subspace_ofFinrankEq [FiniteDimensional K V]
    (h : Module.finrank K V = k) :
    (ofFinrankEq (P := P) h).subspace = ⊤ :=
  rfl

/-- Embed a linear subspace $U \in \mathrm{Gr}_K(k, V)$ as the affine plane through $0$ in $V$. -/
def toAffineSubspace (U : Grassmannian K k V) : AffineGrassmannian K k V :=
  ⟨U.submodule.toAffineSubspace,
    (AffineSubspace.isAffinePlane_toAffineSubspace k U.submodule).mpr U.2⟩

/-- The underlying affine subspace of `toAffineSubspace U` is `U.submodule.toAffineSubspace`. -/
@[simp]
theorem subspace_toAffineSubspace (U : Grassmannian K k V) :
    (toAffineSubspace U).subspace = U.submodule.toAffineSubspace :=
  rfl

/-- Membership in `toAffineSubspace U` coincides with membership in `U`. -/
@[simp, grind =]
theorem mem_toAffineSubspace_iff {U : Grassmannian K k V} {v : V} :
    v ∈ toAffineSubspace U ↔ v ∈ U :=
  Iff.rfl

/-- The direction of `toAffineSubspace U` equals `U`. -/
@[simp]
theorem direction_toAffineSubspace (U : Grassmannian K k V) :
    (toAffineSubspace U).direction = U :=
  Grassmannian.ext (Submodule.toAffineSubspace_direction U.submodule)

variable (K) in
/-- Over any division ring $K$, the affine line Grassmannian `AffineGrassmannian K 1 (Fin 2 → K)`
is nontrivial, witnessed by the two coordinate axes. -/
instance instNontrivialFinTwo :
    Nontrivial (AffineGrassmannian K 1 (Fin 2 → K)) := by
  let U₀ : Grassmannian K 1 (Fin 2 → K) :=
    ⟨_, Submodule.isGrassmannianSubspace_span_single_fin_two K 0⟩
  let U₁ : Grassmannian K 1 (Fin 2 → K) :=
    ⟨_, Submodule.isGrassmannianSubspace_span_single_fin_two K 1⟩
  refine ⟨toAffineSubspace U₀, toAffineSubspace U₁, fun h ↦ ?_⟩
  have hmem : (Pi.single 0 (1 : K) : Fin 2 → K) ∈ toAffineSubspace U₀ :=
    Submodule.subset_span (Set.mem_singleton _)
  rw [h, mem_toAffineSubspace_iff] at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using (congr_fun hc 0).symm)

/-- Pushforward of a $k$-dimensional affine plane along an injective affine map
$f : P \to^a_K P_2$. -/
def map {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (f : P →ᵃ[K] P₂) (hf : Function.Injective f) (A : AffineGrassmannian K k P) :
    AffineGrassmannian K k P₂ :=
  ⟨A.subspace.map f, by
    refine ⟨A.nonempty.image f, ?_⟩
    rw [AffineSubspace.map_direction]
    have hfinj : Function.Injective f.linear := f.linear_injective_iff.mpr hf
    exact ⟨Module.Finite.equiv (A.subspace.direction.equivMapOfInjective f.linear hfinj),
      (LinearEquiv.finrank_eq
        (A.subspace.direction.equivMapOfInjective f.linear hfinj)).symm.trans
        A.finrank_direction⟩⟩

/-- The underlying affine subspace of `A.map f hf` is `A.subspace.map f`. -/
@[simp, grind =]
theorem subspace_map {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (f : P →ᵃ[K] P₂) (hf : Function.Injective f) (A : AffineGrassmannian K k P) :
    (A.map f hf).subspace = A.subspace.map f :=
  rfl

/-- Membership characterization for `AffineGrassmannian.map`. -/
@[simp]
theorem mem_map {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (f : P →ᵃ[K] P₂) (hf : Function.Injective f) (A : AffineGrassmannian K k P) {q : P₂} :
    q ∈ A.map f hf ↔ ∃ p ∈ A, f p = q :=
  AffineSubspace.mem_map

/-- Pushing forward along an injective affine map is injective on `AffineGrassmannian K k P`. -/
theorem map_injective {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (f : P →ᵃ[K] P₂) (hf : Function.Injective f) :
    Function.Injective (AffineGrassmannian.map f hf :
      AffineGrassmannian K k P → AffineGrassmannian K k P₂) := by
  intro A₁ A₂ h
  ext p
  rw [← AffineSubspace.mem_map_iff_mem_of_injective hf (s := A₁.subspace),
    ← AffineSubspace.mem_map_iff_mem_of_injective hf (s := A₂.subspace)]
  exact Set.ext_iff.mp (congr_arg (fun B : AffineGrassmannian K k P₂ ↦ (B : Set P₂)) h) (f p)

/-- Pushing forward along the identity affine map fixes every affine plane. -/
@[simp]
theorem map_id (A : AffineGrassmannian K k P) :
    A.map (AffineMap.id K P) Function.injective_id = A :=
  ext (AffineSubspace.map_id A.subspace)

/-- Functoriality of `AffineGrassmannian.map` under composition. -/
theorem map_comp {W P₂ Z P₃ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    [AddCommGroup Z] [Module K Z] [AddTorsor Z P₃]
    (f : P →ᵃ[K] P₂) (hf : Function.Injective f)
    (g : P₂ →ᵃ[K] P₃) (hg : Function.Injective g) (A : AffineGrassmannian K k P) :
    (A.map f hf).map g hg = A.map (g.comp f) (hg.comp hf) :=
  ext (AffineSubspace.map_map A.subspace f g)

/-- Equivalence `AffineGrassmannian K k P ≃ AffineGrassmannian K k P₂` induced by an affine
equivalence $e : P \simeq^a_K P_2$. -/
def mapEquiv {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (e : P ≃ᵃ[K] P₂) : AffineGrassmannian K k P ≃ AffineGrassmannian K k P₂ where
  toFun := map e.toAffineMap (fun _ _ h ↦ e.injective h)
  invFun := map e.symm.toAffineMap (fun _ _ h ↦ e.symm.injective h)
  left_inv A := by
    apply ext
    change (A.subspace.map e.toAffineMap).map e.symm.toAffineMap = A.subspace
    rw [AffineSubspace.map_map]
    have hid : e.symm.toAffineMap.comp e.toAffineMap = AffineMap.id K P := by
      ext x
      simp
    rw [hid, AffineSubspace.map_id]
  right_inv A := by
    apply ext
    change (A.subspace.map e.symm.toAffineMap).map e.toAffineMap = A.subspace
    rw [AffineSubspace.map_map]
    have hid : e.toAffineMap.comp e.symm.toAffineMap = AffineMap.id K P₂ := by
      ext x
      simp
    rw [hid, AffineSubspace.map_id]

/-- Forward evaluation of `AffineGrassmannian.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (e : P ≃ᵃ[K] P₂) (A : AffineGrassmannian K k P) :
    mapEquiv e A = A.map e.toAffineMap (fun _ _ h ↦ e.injective h) :=
  rfl

/-- Inverse evaluation of `AffineGrassmannian.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply {W P₂ : Type*} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (e : P ≃ᵃ[K] P₂) (A : AffineGrassmannian K k P₂) :
    (mapEquiv e).symm A = A.map e.symm.toAffineMap (fun _ _ h ↦ e.symm.injective h) :=
  rfl

/-- Product of a $k_1$-plane in $P$ and a $k_2$-plane in $P_2$ as a $(k_1 + k_2)$-plane in
$P \times P_2$. -/
def prod {W P₂ : Type*} {k₁ k₂ : ℕ} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (A : AffineGrassmannian K k₁ P) (B : AffineGrassmannian K k₂ P₂) :
    AffineGrassmannian K (k₁ + k₂) (P × P₂) :=
  ⟨A.subspace.prod B.subspace, by
    refine ⟨A.nonempty.prod B.nonempty, ?_⟩
    have hA_ne : A.subspace ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp A.nonempty
    have hB_ne : B.subspace ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp B.nonempty
    rw [AffineSubspace.direction_prod_eq hA_ne hB_ne]
    let e := Submodule.prodEquiv A.subspace.direction B.subspace.direction
    exact ⟨Module.Finite.equiv e.symm, by
      rw [LinearEquiv.finrank_eq e, Module.finrank_prod, A.finrank_direction,
        B.finrank_direction]⟩⟩

/-- Underlying affine subspace of `AffineGrassmannian.prod`. -/
@[simp]
theorem subspace_prod {W P₂ : Type*} {k₁ k₂ : ℕ} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (A : AffineGrassmannian K k₁ P) (B : AffineGrassmannian K k₂ P₂) :
    (A.prod B).subspace = A.subspace.prod B.subspace :=
  rfl

/-- Membership characterization for `AffineGrassmannian.prod`. -/
@[simp, grind =]
theorem mem_prod_iff {W P₂ : Type*} {k₁ k₂ : ℕ} [AddCommGroup W] [Module K W] [AddTorsor W P₂]
    (A : AffineGrassmannian K k₁ P) (B : AffineGrassmannian K k₂ P₂) (x : P × P₂) :
    x ∈ A.prod B ↔ x.1 ∈ A ∧ x.2 ∈ B :=
  AffineSubspace.mem_prod _ _ x

/-- Two points of `AffineGrassmannian K k P` are parallel if their underlying affine subspaces
are parallel. -/
def Parallel (A₁ A₂ : AffineGrassmannian K k P) : Prop :=
  AffineSubspace.Parallel A₁.subspace A₂.subspace

/-- Definitional unfolding of `AffineGrassmannian.Parallel`. -/
theorem parallel_def (A₁ A₂ : AffineGrassmannian K k P) :
    A₁.Parallel A₂ ↔ AffineSubspace.Parallel A₁.subspace A₂.subspace :=
  Iff.rfl

/-- Two affine planes in `AffineGrassmannian K k P` are parallel if and only if they have the
same direction in `Grassmannian K k V`. -/
@[simp, grind =]
theorem parallel_iff_direction_eq {A₁ A₂ : AffineGrassmannian K k P} :
    A₁.Parallel A₂ ↔ A₁.direction = A₂.direction := by
  have h1 : A₁.subspace ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp A₁.nonempty
  have h2 : A₂.subspace ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).mp A₂.nonempty
  rw [parallel_def, AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
    ← Grassmannian.submodule_inj]
  simp [h1, h2]

end DivisionRing

section FiniteCardinality

variable {K V P : Type*} [DivisionRing K] [Finite K] {k : ℕ} [AddCommGroup V] [Module K V]
  [AddTorsor V P]

/-- Every $k$-plane $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ over a finite division ring $K$
is finite as a subset of $P$. -/
theorem finite_carrier (A : AffineGrassmannian K k P) : (A : Set P).Finite := by
  have : Finite A.subspace := AffineSubspace.finite_of_moduleFinite A.subspace
  exact Set.toFinite (A : Set P)

omit [Finite K] in
/-- Over any division ring $K$, `Nat.card A = Nat.card K ^ k` for every
$A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$. -/
theorem natCard_carrier_eq_pow (A : AffineGrassmannian K k P) :
    Nat.card A = Nat.card K ^ k := by
  simpa [A.finrank_direction] using AffineSubspace.natCard_eq_pow_finrank_direction A.nonempty

omit [Finite K] in
/-- Over any division ring $K$, `(A : Set P).ncard = Nat.card K ^ k` for every
$A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$. -/
theorem ncard_carrier_eq_pow (A : AffineGrassmannian K k P) :
    (A : Set P).ncard = Nat.card K ^ k := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_carrier_eq_pow A

/-- Over a finite division ring $K$ and finite-dimensional space $V$, `AffineGrassmannian K k P`
is finite. -/
instance instFinite [FiniteDimensional K V] : Finite (AffineGrassmannian K k P) := by
  have : Module.Finite K (⊤ : AffineSubspace K P).direction :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (AffineSubspace.direction_top K V P)).symm
  have : Finite (⊤ : AffineSubspace K P) := AffineSubspace.finite_of_moduleFinite ⊤
  have : Finite P := Finite.of_equiv (⊤ : AffineSubspace K P) (Equiv.Set.univ P)
  exact Finite.of_injective (fun A : AffineGrassmannian K k P ↦ (A : Set P)) SetLike.coe_injective

end FiniteCardinality

end AffineGrassmannian

end LinearAlgebra

end AffineGrassmannianCore

section CosetProjections

open LinearAlgebra

section ArbitraryDivisionRing

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

namespace AffineSubspace

/-- The affine coset projection map $\pi_U^*(x) = x +_P U$ sending $x \in P$ to the affine
subspace through $x$ with direction $U \le V$. -/
def cosetMap (U : Submodule K V) (x : P) : AffineSubspace K P :=
  mk' x U

/-- Definitional unfolding of `AffineSubspace.cosetMap`. -/
theorem cosetMap_def (U : Submodule K V) (x : P) :
    cosetMap U x = mk' x U :=
  rfl

/-- Membership in `AffineSubspace.cosetMap U x`: $y \in x +_P U \iff y -ᵥ x \in U$. -/
@[simp, grind =]
theorem mem_cosetMap_iff (U : Submodule K V) {x y : P} :
    y ∈ cosetMap U x ↔ y -ᵥ x ∈ U :=
  mem_mk'

/-- Every point $x$ lies in its own coset `cosetMap U x`. -/
theorem self_mem_cosetMap (U : Submodule K V) (x : P) :
    x ∈ cosetMap U x :=
  self_mem_mk' x U

/-- Two points define the same $U$-coset if and only if their difference lies in $U$. -/
@[simp]
theorem cosetMap_eq_iff (U : Submodule K V) {x y : P} :
    cosetMap U x = cosetMap U y ↔ x -ᵥ y ∈ U :=
  mk'_eq_mk'_iff

/-- The direction of `cosetMap U x` is $U$. -/
@[simp]
theorem direction_cosetMap (U : Submodule K V) (x : P) :
    (cosetMap U x).direction = U :=
  direction_mk' x U

/-- The coset image $\pi_U^*(S)$ of a subset $S \subseteq P$ in `AffineSubspace K P`. -/
def cosetImage (U : Submodule K V) (s : Set P) : Set (AffineSubspace K P) :=
  cosetMap U '' s

/-- Definitional unfolding of `AffineSubspace.cosetImage`. -/
theorem cosetImage_def (U : Submodule K V) (s : Set P) :
    cosetImage U s = cosetMap U '' s :=
  rfl

/-- Membership in `AffineSubspace.cosetImage U s`. -/
@[simp, grind =]
theorem mem_cosetImage_iff {U : Submodule K V} {s : Set P} {A : AffineSubspace K P} :
    A ∈ cosetImage U s ↔ ∃ x ∈ s, cosetMap U x = A :=
  Iff.rfl

/-- Monotonicity of `AffineSubspace.cosetImage` in the point set. -/
theorem cosetImage_mono {U : Submodule K V} {s t : Set P} (hst : s ⊆ t) :
    cosetImage U s ⊆ cosetImage U t :=
  Set.image_mono hst

end AffineSubspace

namespace Grassmannian

/-- The affine coset projection $\pi_U^* : P \to \mathrm{Gr}^{\mathrm{aff}}_K(m, P)$ for a
point $U \in \mathrm{Gr}_K(m, V)$, sending $x \in P$ to the affine $m$-plane $x +_P U$. -/
def cosetMap {m : ℕ} (U : Grassmannian K m V) (x : P) : AffineGrassmannian K m P :=
  AffineGrassmannian.mk' x U

/-- Definitional unfolding of `Grassmannian.cosetMap`. -/
theorem cosetMap_def {m : ℕ} (U : Grassmannian K m V) (x : P) :
    cosetMap U x = AffineGrassmannian.mk' x U :=
  rfl

/-- The underlying affine subspace of `Grassmannian.cosetMap U x` is
`AffineSubspace.cosetMap U.submodule x`. -/
@[simp]
theorem subspace_cosetMap {m : ℕ} (U : Grassmannian K m V) (x : P) :
    (cosetMap U x).subspace = AffineSubspace.cosetMap U.submodule x :=
  rfl

/-- Membership in `Grassmannian.cosetMap U x`: $y \in \pi_U^*(x) \iff y -ᵥ x \in U$. -/
@[simp, grind =]
theorem mem_cosetMap_iff {m : ℕ} (U : Grassmannian K m V) {x y : P} :
    y ∈ cosetMap U x ↔ y -ᵥ x ∈ U :=
  Iff.rfl

/-- Every point $x$ lies in `Grassmannian.cosetMap U x`. -/
theorem self_mem_cosetMap {m : ℕ} (U : Grassmannian K m V) (x : P) :
    x ∈ cosetMap U x :=
  AffineGrassmannian.self_mem_mk' x U

/-- Two points map to the same affine plane under `Grassmannian.cosetMap U` if and only if
$x -ᵥ y \in U$. -/
@[simp]
theorem cosetMap_eq_iff {m : ℕ} (U : Grassmannian K m V) {x y : P} :
    cosetMap U x = cosetMap U y ↔ x -ᵥ y ∈ U :=
  AffineGrassmannian.mk'_eq_mk'_iff

/-- The direction of `Grassmannian.cosetMap U x` is `U`. -/
@[simp]
theorem direction_cosetMap {m : ℕ} (U : Grassmannian K m V) (x : P) :
    (cosetMap U x).direction = U :=
  AffineGrassmannian.direction_mk' x U

/-- The coset image $\pi_U^*(S)$ of a subset $S \subseteq P$ in
$\mathrm{Gr}^{\mathrm{aff}}_K(m, P)$. -/
def cosetImage {m : ℕ} (U : Grassmannian K m V) (s : Set P) : Set (AffineGrassmannian K m P) :=
  cosetMap U '' s

/-- Definitional unfolding of `Grassmannian.cosetImage`. -/
theorem cosetImage_def {m : ℕ} (U : Grassmannian K m V) (s : Set P) :
    cosetImage U s = cosetMap U '' s :=
  rfl

/-- Membership in `Grassmannian.cosetImage U s`. -/
@[simp, grind =]
theorem mem_cosetImage_iff {m : ℕ} {U : Grassmannian K m V} {s : Set P}
    {A : AffineGrassmannian K m P} :
    A ∈ cosetImage U s ↔ ∃ x ∈ s, cosetMap U x = A :=
  Iff.rfl

/-- Monotonicity of `Grassmannian.cosetImage` in the point set. -/
theorem cosetImage_mono {m : ℕ} (U : Grassmannian K m V) {s t : Set P} (hst : s ⊆ t) :
    cosetImage U s ⊆ cosetImage U t :=
  Set.image_mono hst

/-- Pushing `Grassmannian.cosetImage U s` along `AffineGrassmannian.subspace` recovers
`AffineSubspace.cosetImage U.submodule s`. -/
theorem image_subspace_cosetImage {m : ℕ} (U : Grassmannian K m V) (s : Set P) :
    AffineGrassmannian.subspace '' cosetImage U s =
      AffineSubspace.cosetImage U.submodule s := by
  ext A
  simp

/-- The cardinality of `Grassmannian.cosetImage U s` equals the cardinality of
`AffineSubspace.cosetImage U.submodule s`. -/
theorem ncard_cosetImage_eq {m : ℕ} (U : Grassmannian K m V) (s : Set P) :
    (cosetImage U s).ncard = (AffineSubspace.cosetImage U.submodule s).ncard := by
  rw [← image_subspace_cosetImage,
    Set.ncard_image_of_injective _ AffineGrassmannian.subspace_injective]

end Grassmannian

end ArbitraryDivisionRing

section FiniteCosetCounts

variable {K V P : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [AddTorsor V P]

private noncomputable def cosetQuotientEquiv {W : AffineSubspace K P} {p : P} (hp : p ∈ W)
    (U : Submodule K V) :
    (W.direction ⧸ U.comap W.direction.subtype) ≃
      AffineSubspace.cosetImage U (W : Set P) where
  toFun := Quotient.lift (fun v ↦ ⟨AffineSubspace.cosetMap U ((v : V) +ᵥ p),
      ⟨(v : V) +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction v.2 hp, rfl⟩⟩) fun v₁ v₂ h ↦ by
    apply Subtype.ext
    rw [AffineSubspace.cosetMap_eq_iff, vadd_vsub_vadd_cancel_right]
    have hq : Submodule.Quotient.mk v₁ =
        (Submodule.Quotient.mk v₂ : W.direction ⧸ U.comap W.direction.subtype) :=
      Quotient.sound h
    exact (Submodule.mem_comap).mp ((Submodule.Quotient.eq _).mp hq)
  invFun A :=
    let x := A.2.choose
    Submodule.Quotient.mk ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction A.2.choose_spec.1 hp⟩
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq]
      let A : AffineSubspace.cosetImage U (W : Set P) :=
        ⟨AffineSubspace.cosetMap U ((v : V) +ᵥ p),
          ⟨(v : V) +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction v.2 hp, rfl⟩⟩
      have hAx : AffineSubspace.cosetMap U A.2.choose = AffineSubspace.cosetMap U ((v : V) +ᵥ p) :=
        A.2.choose_spec.2
      rw [AffineSubspace.cosetMap_eq_iff] at hAx
      rw [Submodule.mem_comap]
      change ((A.2.choose -ᵥ p : V) - (v : V)) ∈ U
      have hvsub : (A.2.choose -ᵥ p : V) - (v : V) = A.2.choose -ᵥ ((v : V) +ᵥ p) := by
        rw [vsub_vadd_eq_vsub_sub]
      rw [hvsub]
      exact hAx
  right_inv A := by
    apply Subtype.ext
    change AffineSubspace.cosetMap U (((A.2.choose -ᵥ p : V) +ᵥ p)) = A.1
    rw [vsub_vadd]
    exact A.2.choose_spec.2

omit [Finite K] in
private theorem finrank_comap_subtype_eq_finrank_inf (W U : Submodule K V) :
    Module.finrank K (U.comap W.subtype) = Module.finrank K ↥(W ⊓ U) := by
  have e : U.comap W.subtype ≃ₗ[K] ↥(W ⊓ U) :=
    { toFun := fun ⟨⟨v, hvW⟩, hvU⟩ ↦ ⟨v, hvW, hvU⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨v, hvW, hvU⟩ ↦ ⟨⟨v, hvW⟩, hvU⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact LinearEquiv.finrank_eq e

namespace AffineSubspace

/-- Over a finite division ring $K$ and a finite-dimensional space $V$, any finite subset
$s \subseteq P$ satisfies $|s| \le |\pi_U^*(s)| \cdot |K|^{\dim_K U}$. -/
theorem ncard_le_ncard_cosetImage_mul_pow [FiniteDimensional K V]
    (U : Submodule K V) (s : Set P) :
    s.ncard ≤ (cosetImage U s).ncard * Nat.card K ^ Module.finrank K U := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, _⟩
  · simp
  have : Module.Finite K (⊤ : AffineSubspace K P).direction :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (AffineSubspace.direction_top K V P)).symm
  have : Finite (⊤ : AffineSubspace K P) := AffineSubspace.finite_of_moduleFinite ⊤
  have : Finite P := Finite.of_equiv (⊤ : AffineSubspace K P) (Equiv.Set.univ P)
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (AffineSubspace K P) := Fintype.ofFinite (AffineSubspace K P)
  let sFin := s.toFinite.toFinset
  let imFin := sFin.image (cosetMap U)
  have hs : s.ncard = sFin.card := by
    rw [Set.ncard_eq_toFinset_card s s.toFinite]
  have him : (cosetImage U s).ncard = imFin.card := by
    rw [cosetImage_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext A
    simp [sFin, imFin]
  rw [hs, him]
  calc sFin.card
      = ∑ A ∈ imFin, (sFin.filter (fun x ↦ cosetMap U x = A)).card :=
        Finset.card_eq_sum_card_fiberwise (f := cosetMap U) (fun x hx ↦
          Finset.mem_image_of_mem _ hx)
    _ ≤ ∑ _A ∈ imFin, Nat.card K ^ Module.finrank K U := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hA
        have hsub : (sFin.filter (fun x ↦ cosetMap U x = cosetMap U x₀) : Set P) ⊆
            (cosetMap U x₀ : Set P) := by
          intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          rw [← hx.2]
          exact self_mem_cosetMap U x
        have hfin : (cosetMap U x₀ : Set P).Finite := by
          have : Finite (cosetMap U x₀) := finite_of_moduleFinite (cosetMap U x₀)
          exact Set.toFinite _
        have hnc : (sFin.filter (fun x ↦ cosetMap U x = cosetMap U x₀)).card ≤
            (cosetMap U x₀ : Set P).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub hfin
        rw [← Nat.card_coe_set_eq] at hnc
        change (sFin.filter (fun x ↦ cosetMap U x = cosetMap U x₀)).card ≤
            Nat.card (cosetMap U x₀) at hnc
        have hne : (cosetMap U x₀ : Set P).Nonempty := ⟨x₀, self_mem_cosetMap U x₀⟩
        rw [natCard_eq_pow_finrank_direction hne, direction_cosetMap] at hnc
        exact hnc
    _ = imFin.card * Nat.card K ^ Module.finrank K U := by
        rw [Finset.sum_const, smul_eq_mul]

omit [Finite K] in
/-- Exact coset-image cardinality for a nonempty affine subspace $W \subseteq P$:
$|\pi_U^*(W)| = |K|^{\dim_K \overrightarrow{W} - \dim_K(\overrightarrow{W} \cap U)}$. -/
theorem ncard_cosetImage_of_affineSubspace [FiniteDimensional K V]
    (U : Submodule K V) {W : AffineSubspace K P} (hW : (W : Set P).Nonempty) :
    (cosetImage U (W : Set P)).ncard =
      Nat.card K ^ (Module.finrank K W.direction - Module.finrank K ↥(W.direction ⊓ U)) := by
  obtain ⟨p, hp⟩ := hW
  have heq := (cosetQuotientEquiv hp U).symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Module.natCard_eq_pow_finrank (K := K)]
  have hadd := Submodule.finrank_quotient_add_finrank (U.comap W.direction.subtype)
  rw [finrank_comap_subtype_eq_finrank_inf W.direction U] at hadd
  have hsub : Module.finrank K (W.direction ⧸ U.comap W.direction.subtype) =
      Module.finrank K W.direction - Module.finrank K ↥(W.direction ⊓ U) :=
    Nat.eq_sub_of_add_eq hadd
  rw [hsub]

omit [Finite K] in
/-- Exact coset-image cardinality for a linear submodule $W \le V$:
$|\pi_U^*(W)| = |K|^{\dim_K W - \dim_K(W \cap U)}$. -/
theorem ncard_cosetImage_submodule [FiniteDimensional K V]
    (U W : Submodule K V) :
    (cosetImage U (W : Set V)).ncard =
      Nat.card K ^ (Module.finrank K W - Module.finrank K ↥(W ⊓ U)) := by
  have h := ncard_cosetImage_of_affineSubspace U
    (W := W.toAffineSubspace) ⟨(0 : V), Submodule.mem_toAffineSubspace.mpr W.zero_mem⟩
  have h1 : Module.finrank K W.toAffineSubspace.direction = Module.finrank K W :=
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction W))
  have h2 : Module.finrank K ↥(W.toAffineSubspace.direction ⊓ U) = Module.finrank K ↥(W ⊓ U) :=
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (by rw [Submodule.toAffineSubspace_direction]))
  rw [Submodule.coe_toAffineSubspace, h1, h2] at h
  exact h

end AffineSubspace

namespace Grassmannian

omit [Finite K] in
/-- Exact coset-image cardinality for $U \in \mathrm{Gr}_K(m, V)$ on a linear submodule $W \le V$:
$|\pi_U^*(W)| = |K|^{\dim_K W - \dim_K(W \cap U)}$. -/
theorem ncard_cosetImage_submodule [FiniteDimensional K V] {m : ℕ}
    (U : Grassmannian K m V) (W : Submodule K V) :
    (cosetImage U (W : Set V)).ncard =
      Nat.card K ^ (Module.finrank K W - Module.finrank K ↥(W ⊓ U.submodule)) := by
  rw [ncard_cosetImage_eq]
  exact AffineSubspace.ncard_cosetImage_submodule U.submodule W

omit [Finite K] in
/-- Exact coset-image cardinality for $U \in \mathrm{Gr}_K(m, V)$ on a nonempty affine subspace
$W \subseteq P$:
$|\pi_U^*(W)| = |K|^{\dim_K \overrightarrow{W} - \dim_K(\overrightarrow{W} \cap U)}$. -/
theorem ncard_cosetImage_of_affineSubspace [FiniteDimensional K V] {m : ℕ}
    (U : Grassmannian K m V) {W : AffineSubspace K P} (hW : (W : Set P).Nonempty) :
    (cosetImage U (W : Set P)).ncard =
      Nat.card K ^ (Module.finrank K W.direction -
        Module.finrank K ↥(W.direction ⊓ U.submodule)) := by
  rw [ncard_cosetImage_eq]
  exact AffineSubspace.ncard_cosetImage_of_affineSubspace U.submodule hW

/-- Coset-image bound characterization on a submodule $W \le V$:
$|\pi_U^*(W)| \le |K|^l$ if and only if $\dim_K W - l \le \dim_K(W \cap U)$. -/
theorem ncard_cosetImage_submodule_le_iff [FiniteDimensional K V] {m : ℕ}
    (U : Grassmannian K m V) (W : Submodule K V) (l : ℕ) :
    (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l ↔
      Module.finrank K W - l ≤ Module.finrank K ↥(W ⊓ U.submodule) := by
  rw [ncard_cosetImage_submodule]
  have hK : 1 < Nat.card K := Finite.one_lt_card
  rw [Nat.pow_le_pow_iff_right hK]
  omega

end Grassmannian

end FiniteCosetCounts

end CosetProjections
