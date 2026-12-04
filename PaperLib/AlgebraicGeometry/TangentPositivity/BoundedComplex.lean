module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Tensor

/-!
# Bounded Cochain Complexes and Flat Base Change

This module provides a lightweight, universe-polymorphic theory of bounded cochain complexes of
`R`-modules over a commutative ring `R`, designed for the ordered Čech–de Rham complex in
Deligne–Illusie Cartier splitting and for cohomology base change during characteristic-zero
spreading out.

## Main definitions

- `AlgebraicGeometry.BoundedComplex`: a cochain complex `C` of `R`-modules vanishing in degrees
  `≥ N`, together with its explicit cohomology `BoundedComplex.cohom`.
- `AlgebraicGeometry.BoundedComplex.baseChange`: the base change `C ⊗_R S` along an `R`-algebra
  `S`.

## Main results

- `AlgebraicGeometry.BoundedComplex.connectHom`: the connecting homomorphism and exactness of the
  six-term cohomology sequence for a short exact sequence of bounded complexes.
- `AlgebraicGeometry.flat_of_shortExact_of_flat`: in a short exact sequence `0 → A → B → C → 0`
  with `B`, `C` flat, `A` is flat and `M ⊗ A → M ⊗ B` is injective for every `R`-module `M`.
- `AlgebraicGeometry.BoundedComplex.nonempty_cohom_baseChange_equiv`: for a bounded complex `C` of
  flat `R`-modules with finite free cohomology `H^q(C) ≃ₗ[R] (Fin (d q) → R)`, the base change
  `C ⊗_R S` along any `R`-algebra `S` satisfies `H^q(C ⊗_R S) ≃ₗ[S] (Fin (d q) → S)`.
-/

public section

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Bounded Cochain Complexes and Six-Term Cohomology Sequence -/

/-- A cochain complex of `R`-modules concentrated in degrees `0, …, N - 1`. -/
structure BoundedComplex (R : Type u) [CommRing R] (N : ℕ) where
  /-- The underlying family of `R`-modules. -/
  obj : ℕ → Type u
  /-- Additive group structure on each degree. -/
  addCommGroup : ∀ q, AddCommGroup (obj q)
  /-- `R`-module structure on each degree. -/
  module : ∀ q, Module R (obj q)
  /-- The cochain differential `d^q : C^q → C^{q + 1}`. -/
  d : ∀ q, obj q →ₗ[R] obj (q + 1)
  /-- The differential squares to zero. -/
  d_comp_d : ∀ q (x : obj q), d (q + 1) (d q x) = 0
  /-- The complex vanishes in degrees `≥ N`. -/
  vanish : ∀ q, N ≤ q → Subsingleton (obj q)

attribute [instance] BoundedComplex.addCommGroup BoundedComplex.module

namespace BoundedComplex

variable {R : Type u} [CommRing R]

/-- The coboundary submodule `B^q(C) ⊆ Z^q(C) = ker(d^q)`. -/
@[expose]
def bdry {N : ℕ} (C : BoundedComplex R N) : ∀ q, Submodule R (LinearMap.ker (C.d q))
  | 0 => ⊥
  | q + 1 => LinearMap.range ((C.d q).codRestrict (LinearMap.ker (C.d (q + 1))) (C.d_comp_d q))

@[simp]
lemma bdry_zero {N : ℕ} (C : BoundedComplex R N) : C.bdry 0 = ⊥ := rfl

lemma mem_bdry_succ {N : ℕ} (C : BoundedComplex R N) (q : ℕ)
    (x : LinearMap.ker (C.d (q + 1))) :
    x ∈ C.bdry (q + 1) ↔ ∃ y : C.obj q, C.d q y = x.1 := by
  simp only [bdry, LinearMap.mem_range, Subtype.ext_iff]
  rfl

/-- The degree-`q` cohomology `R`-module `H^q(C) = ker(d^q) / im(d^{q-1})`. -/
abbrev cohom {N : ℕ} (C : BoundedComplex R N) (q : ℕ) : Type u :=
  LinearMap.ker (C.d q) ⧸ C.bdry q

/-- The cohomology class represented by a cocycle `x ∈ ker(d^q)`. -/
@[expose]
def cohomMk {N : ℕ} (C : BoundedComplex R N) (q : ℕ) (x : C.obj q) (hx : C.d q x = 0) :
    C.cohom q :=
  Submodule.Quotient.mk ⟨x, LinearMap.mem_ker.mpr hx⟩

lemma cohomMk_sub {N : ℕ} (C : BoundedComplex R N) (q : ℕ)
    (x y : C.obj q) (hx : C.d q x = 0) (hy : C.d q y = 0) :
    C.cohomMk q x hx - C.cohomMk q y hy =
      C.cohomMk q (x - y) (by rw [map_sub, hx, hy, sub_self]) := rfl

lemma cohomMk_eq_zero_zero {N : ℕ} (C : BoundedComplex R N) (x : C.obj 0) (hx : C.d 0 x = 0) :
    C.cohomMk 0 x hx = 0 ↔ x = 0 := by
  rw [cohomMk, Submodule.Quotient.mk_eq_zero, bdry_zero, Submodule.mem_bot, Subtype.ext_iff]
  rfl

lemma cohomMk_eq_zero_succ {N : ℕ} (C : BoundedComplex R N) (q : ℕ)
    (x : C.obj (q + 1)) (hx : C.d (q + 1) x = 0) :
    C.cohomMk (q + 1) x hx = 0 ↔ ∃ y : C.obj q, C.d q y = x := by
  simp [cohomMk, Submodule.Quotient.mk_eq_zero, mem_bdry_succ]

lemma cohom_subsingleton_of_ge {N : ℕ} (C : BoundedComplex R N) {q : ℕ} (hq : N ≤ q) :
    Subsingleton (C.cohom q) := by
  have _ : Subsingleton (C.obj q) := C.vanish q hq
  exact inferInstance

/-- A morphism of bounded cochain complexes over `R`. -/
structure Hom {N₁ N₂ : ℕ} (C₁ : BoundedComplex R N₁) (C₂ : BoundedComplex R N₂) where
  /-- The component linear map in each degree. -/
  f : ∀ q, C₁.obj q →ₗ[R] C₂.obj q
  /-- Commutativity with the differentials. -/
  comm : ∀ q (x : C₁.obj q), C₂.d q (f q x) = f (q + 1) (C₁.d q x)

/-- The identity morphism on a bounded cochain complex. -/
@[expose]
def Hom.id {N : ℕ} (C : BoundedComplex R N) : Hom C C where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of morphisms of bounded cochain complexes. -/
@[expose]
def Hom.comp {N₁ N₂ N₃ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    {C₃ : BoundedComplex R N₃} (g : Hom C₂ C₃) (f : Hom C₁ C₂) : Hom C₁ C₃ where
  f q := (g.f q).comp (f.f q)
  comm q x := by simp [g.comm, f.comm]

@[simp]
lemma Hom.id_f {N : ℕ} (C : BoundedComplex R N) (q : ℕ) (x : C.obj q) :
    (Hom.id C).f q x = x := rfl

@[simp]
lemma Hom.comp_f {N₁ N₂ N₃ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} {C₃ : BoundedComplex R N₃}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (q : ℕ) (x : C₁.obj q) :
    (g.comp f).f q x = g.f q (f.f q x) := rfl

/-- The linear map on degree-`q` cohomology induced by a morphism of bounded complexes. -/
@[expose]
def cohomMap {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    (φ : Hom C₁ C₂) (q : ℕ) : C₁.cohom q →ₗ[R] C₂.cohom q :=
  Submodule.mapQ (C₁.bdry q) (C₂.bdry q)
    ((φ.f q).restrict (p := LinearMap.ker (C₁.d q)) (q := LinearMap.ker (C₂.d q))
      fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [φ.comm q x, hx, map_zero])
    (by
      cases q with
      | zero => simp
      | succ q =>
        intro x hx
        rw [Submodule.mem_comap, mem_bdry_succ]
        obtain ⟨y, hy⟩ := (C₁.mem_bdry_succ q x).mp hx
        exact ⟨φ.f q y, by rw [φ.comm q y, hy]; rfl⟩)

@[simp]
lemma cohomMap_mk {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    (φ : Hom C₁ C₂) (q : ℕ) (x : C₁.obj q) (hx : C₁.d q x = 0) :
    cohomMap φ q (C₁.cohomMk q x hx) =
      C₂.cohomMk q (φ.f q x) (by rw [φ.comm q x, hx, map_zero]) := rfl

@[simp]
lemma cohomMap_id {N : ℕ} (C : BoundedComplex R N) (q : ℕ) :
    cohomMap (Hom.id C) q = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

@[simp]
lemma cohomMap_comp {N₁ N₂ N₃ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} {C₃ : BoundedComplex R N₃}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (q : ℕ) :
    cohomMap (g.comp f) q = (cohomMap g q).comp (cohomMap f q) := by
  ext ⟨x, hx⟩
  rfl

/-- A morphism of bounded complexes is a quasi-isomorphism if it induces bijections on all
cohomology modules. -/
@[expose]
def IsQuasiIso {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    (φ : Hom C₁ C₂) : Prop :=
  ∀ q, Function.Bijective (cohomMap φ q)

/-- Chain-homotopic morphisms of bounded complexes induce the same map on cohomology. -/
theorem cohomMap_eq_of_homotopy {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} (φ ψ : Hom C₁ C₂)
    (s : ∀ q, C₁.obj (q + 1) →ₗ[R] C₂.obj q)
    (h0 : ∀ x : C₁.obj 0, φ.f 0 x - ψ.f 0 x = s 0 (C₁.d 0 x))
    (hsucc : ∀ q (x : C₁.obj (q + 1)),
      φ.f (q + 1) x - ψ.f (q + 1) x = C₂.d q (s q x) + s (q + 1) (C₁.d (q + 1) x))
    (q : ℕ) :
    cohomMap φ q = cohomMap ψ q := by
  ext ⟨x, hx⟩
  have hx' : C₁.d q x = 0 := LinearMap.mem_ker.mp hx
  have hdiff : cohomMap φ q (C₁.cohomMk q x hx') - cohomMap ψ q (C₁.cohomMk q x hx') = 0 := by
    rw [cohomMap_mk, cohomMap_mk, cohomMk_sub]
    cases q with
    | zero =>
      rw [cohomMk_eq_zero_zero, h0 x, hx', map_zero]
    | succ q =>
      rw [cohomMk_eq_zero_succ]
      refine ⟨s q x, ?_⟩
      rw [hsucc q x, hx', map_zero, add_zero]
  exact sub_eq_zero.mp hdiff

section ShortExactSequence

variable {N₁ N₂ N₃ : ℕ} {A : BoundedComplex R N₁} {B : BoundedComplex R N₂}
  {C : BoundedComplex R N₃} {f : Hom A B} {g : Hom B C}

/-- Exactness of `H^q(A) → H^q(B) → H^q(C)` for a short exact sequence of bounded complexes. -/
theorem exact_cohomMap_cohomMap
    (hf : ∀ q, Function.Injective (f.f q))
    (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q)) (q : ℕ) :
    Function.Exact (cohomMap f q) (cohomMap g q) := by
  intro y
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hb' : B.d q b = 0 := LinearMap.mem_ker.mp hb
  constructor
  · intro hgy
    have hgb : C.cohomMk q (g.f q b) (by rw [g.comm q b, hb', map_zero]) = 0 := hgy
    cases q with
    | zero =>
      have h0 : g.f 0 b = 0 := (C.cohomMk_eq_zero_zero _ _).mp hgb
      obtain ⟨a, ha⟩ := (hex 0 b).mp h0
      have ha_coc : A.d 0 a = 0 := hf 1 (by rw [← f.comm, ha, hb', map_zero])
      refine ⟨A.cohomMk 0 a ha_coc, ?_⟩
      rw [cohomMap_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext ha)
    | succ q =>
      obtain ⟨c, hc⟩ := (C.cohomMk_eq_zero_succ q _ _).mp hgb
      obtain ⟨b₁, hb₁⟩ := hg q c
      have hdiff : g.f (q + 1) (b - B.d q b₁) = 0 := by
        rw [map_sub, ← g.comm q b₁, hb₁, hc, sub_self]
      obtain ⟨a, ha⟩ := (hex (q + 1) (b - B.d q b₁)).mp hdiff
      have ha_coc : A.d (q + 1) a = 0 :=
        hf (q + 2) (by rw [← f.comm, ha, map_sub, hb', B.d_comp_d, sub_self, map_zero])
      refine ⟨A.cohomMk (q + 1) a ha_coc, ?_⟩
      rw [cohomMap_mk]
      apply eq_of_sub_eq_zero
      change B.cohomMk (q + 1) (f.f (q + 1) a) _ - B.cohomMk (q + 1) b hb' = 0
      rw [cohomMk_sub, cohomMk_eq_zero_succ]
      exact ⟨-b₁, by rw [map_neg, ha]; abel⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have ha' : A.d q a = 0 := LinearMap.mem_ker.mp ha
    change cohomMap g q (cohomMap f q (A.cohomMk q a ha')) = 0
    rw [cohomMap_mk, cohomMap_mk]
    have h0 : g.f q (f.f q a) = 0 := (hex q (f.f q a)).mpr ⟨a, rfl⟩
    have heq : (⟨g.f q (f.f q a), LinearMap.mem_ker.mpr
        (by rw [g.comm, f.comm, ha', map_zero, map_zero])⟩ :
        LinearMap.ker (C.d q)) = 0 := Subtype.ext h0
    change Submodule.Quotient.mk _ = 0
    rw [heq]
    rfl

/-- Connecting homomorphism `δ^q : H^q(C) →ₗ[R] H^{q + 1}(A)` of a short exact sequence of
bounded complexes. -/
noncomputable def connectHom
    (hf : ∀ q, Function.Injective (f.f q))
    (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q)) (q : ℕ) :
    C.cohom q →ₗ[R] A.cohom (q + 1) := by
  have hexist (c : LinearMap.ker (C.d q)) :
      ∃ a : A.obj (q + 1), A.d (q + 1) a = 0 ∧
        ∃ b : B.obj q, g.f q b = c.1 ∧ f.f (q + 1) a = B.d q b := by
    obtain ⟨b, hb⟩ := hg q c.1
    have hgb : g.f (q + 1) (B.d q b) = 0 := by rw [← g.comm q b, hb, LinearMap.mem_ker.mp c.2]
    obtain ⟨a, ha⟩ := (hex (q + 1) (B.d q b)).mp hgb
    have ha_coc : A.d (q + 1) a = 0 := hf (q + 2) (by rw [← f.comm, ha, B.d_comp_d, map_zero])
    exact ⟨a, ha_coc, b, hb, ha⟩
  have huniq (c : LinearMap.ker (C.d q)) (a₁ a₂ : A.obj (q + 1))
      (ha₁ : A.d (q + 1) a₁ = 0) (ha₂ : A.d (q + 1) a₂ = 0)
      (b₁ b₂ : B.obj q) (hb₁ : g.f q b₁ = c.1) (hb₂ : g.f q b₂ = c.1)
      (hd₁ : f.f (q + 1) a₁ = B.d q b₁) (hd₂ : f.f (q + 1) a₂ = B.d q b₂) :
      A.cohomMk (q + 1) a₁ ha₁ = A.cohomMk (q + 1) a₂ ha₂ := by
    have hgb : g.f q (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
    obtain ⟨a', ha'⟩ := (hex q (b₁ - b₂)).mp hgb
    apply eq_of_sub_eq_zero
    rw [cohomMk_sub, cohomMk_eq_zero_succ]
    refine ⟨a', hf (q + 1) ?_⟩
    rw [← f.comm q a', ha', map_sub, map_sub, hd₁, hd₂]
  let φ : LinearMap.ker (C.d q) →ₗ[R] A.cohom (q + 1) :=
    { toFun := fun c ↦ A.cohomMk (q + 1) (hexist c).choose (hexist c).choose_spec.1
      map_add' := fun c₁ c₂ ↦ by
        obtain ⟨b₁, hb₁, hd₁⟩ := (hexist c₁).choose_spec.2
        obtain ⟨b₂, hb₂, hd₂⟩ := (hexist c₂).choose_spec.2
        obtain ⟨b₃, hb₃, hd₃⟩ := (hexist (c₁ + c₂)).choose_spec.2
        have hadd : A.cohomMk (q + 1) (hexist c₁).choose (hexist c₁).choose_spec.1 +
            A.cohomMk (q + 1) (hexist c₂).choose (hexist c₂).choose_spec.1 =
            A.cohomMk (q + 1) ((hexist c₁).choose + (hexist c₂).choose)
              (by rw [map_add, (hexist c₁).choose_spec.1, (hexist c₂).choose_spec.1,
                add_zero]) := rfl
        rw [hadd]
        exact huniq (c₁ + c₂) _ _ _ _ b₃ (b₁ + b₂) hb₃
          (by rw [map_add, hb₁, hb₂]; rfl) hd₃ (by rw [map_add, map_add, hd₁, hd₂])
      map_smul' := fun r c ↦ by
        obtain ⟨b₁, hb₁, hd₁⟩ := (hexist c).choose_spec.2
        obtain ⟨b₂, hb₂, hd₂⟩ := (hexist (r • c)).choose_spec.2
        have hsmul : r • A.cohomMk (q + 1) (hexist c).choose (hexist c).choose_spec.1 =
            A.cohomMk (q + 1) (r • (hexist c).choose)
              (by rw [map_smul, (hexist c).choose_spec.1, smul_zero]) := rfl
        change A.cohomMk (q + 1) (hexist (r • c)).choose _ =
          r • A.cohomMk (q + 1) (hexist c).choose _
        rw [hsmul]
        exact huniq (r • c) _ _ _ _ b₂ (r • b₁) hb₂
          (by rw [map_smul, hb₁]; rfl) hd₂ (by rw [map_smul, map_smul, hd₁]) }
  refine Submodule.liftQ (C.bdry q) φ fun c hc ↦ ?_
  rw [LinearMap.mem_ker]
  obtain ⟨b, hb, hd⟩ := (hexist c).choose_spec.2
  cases q with
  | zero =>
    have hc0 : c.1 = 0 := by
      have : c = 0 := hc
      exact congrArg Subtype.val this
    exact (huniq c (hexist c).choose 0 (hexist c).choose_spec.1 (map_zero _) b 0 hb
      (by rw [map_zero, hc0]) hd (by rw [map_zero, map_zero]))
  | succ q =>
    obtain ⟨c', hc'⟩ := (C.mem_bdry_succ q c).mp hc
    obtain ⟨b', hb'⟩ := hg q c'
    have hgb' : g.f (q + 1) (B.d q b') = c.1 := by rw [← g.comm q b', hb', hc']
    exact huniq c (hexist c).choose 0 (hexist c).choose_spec.1 (map_zero _) b (B.d q b') hb
      hgb' hd (by rw [B.d_comp_d, map_zero])

lemma connectHom_apply
    (hf : ∀ q, Function.Injective (f.f q))
    (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q)) (q : ℕ)
    {c : C.obj q} (hc : C.d q c = 0) {b : B.obj q} (hb : g.f q b = c)
    {a : A.obj (q + 1)} (ha : A.d (q + 1) a = 0) (hd : f.f (q + 1) a = B.d q b) :
    connectHom hf hg hex q (C.cohomMk q c hc) = A.cohomMk (q + 1) a ha := by
  have hexist (c' : LinearMap.ker (C.d q)) :
      ∃ a₀ : A.obj (q + 1), A.d (q + 1) a₀ = 0 ∧
        ∃ b₀ : B.obj q, g.f q b₀ = c'.1 ∧ f.f (q + 1) a₀ = B.d q b₀ := by
    obtain ⟨b₀, hb₀⟩ := hg q c'.1
    have hgb₀ : g.f (q + 1) (B.d q b₀) = 0 := by
      rw [← g.comm q b₀, hb₀, LinearMap.mem_ker.mp c'.2]
    obtain ⟨a₀, ha₀⟩ := (hex (q + 1) (B.d q b₀)).mp hgb₀
    have ha₀_coc : A.d (q + 1) a₀ = 0 :=
      hf (q + 2) (by rw [← f.comm, ha₀, B.d_comp_d, map_zero])
    exact ⟨a₀, ha₀_coc, b₀, hb₀, ha₀⟩
  let cK : LinearMap.ker (C.d q) := ⟨c, LinearMap.mem_ker.mpr hc⟩
  have hspec : ∃ (a₀ : A.obj (q + 1)) (ha₀ : A.d (q + 1) a₀ = 0) (b₀ : B.obj q),
      g.f q b₀ = c ∧ f.f (q + 1) a₀ = B.d q b₀ ∧
      connectHom hf hg hex q (C.cohomMk q c hc) = A.cohomMk (q + 1) a₀ ha₀ := by
    have hval : connectHom hf hg hex q (C.cohomMk q c hc) =
        A.cohomMk (q + 1) (hexist cK).choose (hexist cK).choose_spec.1 := rfl
    obtain ⟨b₀, hb₀, hd₀⟩ := (hexist cK).choose_spec.2
    exact ⟨(hexist cK).choose, (hexist cK).choose_spec.1, b₀, hb₀, hd₀, hval⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hd₀, heq⟩ := hspec
  rw [heq]
  have hgb : g.f q (b₀ - b) = 0 := by rw [map_sub, hb₀, hb, sub_self]
  obtain ⟨a', ha'⟩ := (hex q (b₀ - b)).mp hgb
  apply eq_of_sub_eq_zero
  rw [cohomMk_sub, cohomMk_eq_zero_succ]
  refine ⟨a', hf (q + 1) ?_⟩
  rw [← f.comm q a', ha', map_sub, map_sub, hd₀, hd]

/-- Exactness of `H^q(B) → H^q(C) → H^{q + 1}(A)`. -/
theorem exact_cohomMap_connectHom
    (hf : ∀ q, Function.Injective (f.f q))
    (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q)) (q : ℕ) :
    Function.Exact (cohomMap g q) (connectHom hf hg hex q) := by
  intro z
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hc' : C.d q c = 0 := LinearMap.mem_ker.mp hc
  constructor
  · intro hδ
    obtain ⟨b, hb⟩ := hg q c
    have hgb : g.f (q + 1) (B.d q b) = 0 := by rw [← g.comm q b, hb, hc']
    obtain ⟨a, ha⟩ := (hex (q + 1) (B.d q b)).mp hgb
    have ha_coc : A.d (q + 1) a = 0 := hf (q + 2) (by rw [← f.comm, ha, B.d_comp_d, map_zero])
    have heq := connectHom_apply hf hg hex q hc' hb ha_coc ha
    change connectHom hf hg hex q (C.cohomMk q c hc') = 0 at hδ
    rw [heq] at hδ
    obtain ⟨a', ha'⟩ := (A.cohomMk_eq_zero_succ q a ha_coc).mp hδ
    have hb_coc : B.d q (b - f.f q a') = 0 := by
      rw [map_sub, f.comm q a', ha', ha, sub_self]
    refine ⟨B.cohomMk q (b - f.f q a') hb_coc, ?_⟩
    rw [cohomMap_mk]
    have hgb' : g.f q (b - f.f q a') = c := by
      rw [map_sub, hb, (hex q (f.f q a')).mpr ⟨a', rfl⟩, sub_zero]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hgb')
  · rintro ⟨y, hy⟩
    rw [← hy]
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hb' : B.d q b = 0 := LinearMap.mem_ker.mp hb
    change connectHom hf hg hex q (cohomMap g q (B.cohomMk q b hb')) = 0
    rw [cohomMap_mk]
    exact connectHom_apply hf hg hex q (by rw [g.comm, hb', map_zero]) rfl (map_zero _)
      (by rw [hb', map_zero])

/-- Exactness of `H^q(C) → H^{q + 1}(A) → H^{q + 1}(B)`. -/
theorem exact_connectHom_cohomMap
    (hf : ∀ q, Function.Injective (f.f q))
    (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q)) (q : ℕ) :
    Function.Exact (connectHom hf hg hex q) (cohomMap f (q + 1)) := by
  intro x
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have ha' : A.d (q + 1) a = 0 := LinearMap.mem_ker.mp ha
  constructor
  · intro hfx
    change cohomMap f (q + 1) (A.cohomMk (q + 1) a ha') = 0 at hfx
    rw [cohomMap_mk, cohomMk_eq_zero_succ] at hfx
    obtain ⟨b, hb⟩ := hfx
    have hc : C.d q (g.f q b) = 0 := by
      rw [g.comm q b, hb]
      exact (hex (q + 1) (f.f (q + 1) a)).mpr ⟨a, rfl⟩
    refine ⟨C.cohomMk q (g.f q b) hc, ?_⟩
    exact connectHom_apply hf hg hex q hc rfl ha' hb.symm
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hc' : C.d q c = 0 := LinearMap.mem_ker.mp hc
    obtain ⟨b, hb⟩ := hg q c
    have hgb : g.f (q + 1) (B.d q b) = 0 := by rw [← g.comm q b, hb, hc']
    obtain ⟨a', ha'⟩ := (hex (q + 1) (B.d q b)).mp hgb
    have ha'_coc : A.d (q + 1) a' = 0 := hf (q + 2) (by rw [← f.comm, ha', B.d_comp_d, map_zero])
    change cohomMap f (q + 1) (connectHom hf hg hex q (C.cohomMk q c hc')) = 0
    rw [connectHom_apply hf hg hex q hc' hb ha'_coc ha', cohomMap_mk, cohomMk_eq_zero_succ]
    exact ⟨b, ha'.symm⟩

/-- Naturality of the connecting homomorphism for a morphism of short exact sequences. -/
theorem connectHom_naturality
    {N₁' N₂' N₃' : ℕ} {A' : BoundedComplex R N₁'} {B' : BoundedComplex R N₂'}
    {C' : BoundedComplex R N₃'} {f' : Hom A' B'} {g' : Hom B' C'}
    (hf : ∀ q, Function.Injective (f.f q)) (hg : ∀ q, Function.Surjective (g.f q))
    (hex : ∀ q, Function.Exact (f.f q) (g.f q))
    (hf' : ∀ q, Function.Injective (f'.f q)) (hg' : ∀ q, Function.Surjective (g'.f q))
    (hex' : ∀ q, Function.Exact (f'.f q) (g'.f q))
    (α : Hom A A') (β : Hom B B') (γ : Hom C C')
    (hsq₁ : ∀ q x, β.f q (f.f q x) = f'.f q (α.f q x))
    (hsq₂ : ∀ q x, γ.f q (g.f q x) = g'.f q (β.f q x)) (q : ℕ) :
    (cohomMap α (q + 1)).comp (connectHom hf hg hex q) =
      (connectHom hf' hg' hex' q).comp (cohomMap γ q) := by
  ext ⟨c, hc⟩
  have hc' : C.d q c = 0 := LinearMap.mem_ker.mp hc
  obtain ⟨b, hb⟩ := hg q c
  have hgb : g.f (q + 1) (B.d q b) = 0 := by rw [← g.comm q b, hb, hc']
  obtain ⟨a, ha⟩ := (hex (q + 1) (B.d q b)).mp hgb
  have ha_coc : A.d (q + 1) a = 0 := hf (q + 2) (by rw [← f.comm, ha, B.d_comp_d, map_zero])
  change cohomMap α (q + 1) (connectHom hf hg hex q (C.cohomMk q c hc')) =
    connectHom hf' hg' hex' q (cohomMap γ q (C.cohomMk q c hc'))
  rw [connectHom_apply hf hg hex q hc' hb ha_coc ha, cohomMap_mk, cohomMap_mk]
  symm
  refine connectHom_apply hf' hg' hex' q (by rw [γ.comm, hc', map_zero])
    (by rw [← hsq₂ q b, hb]) (by rw [α.comm, ha_coc, map_zero]) ?_
  rw [← hsq₁ (q + 1) a, ha, β.comm q b]

end ShortExactSequence

/-- Elementary five lemma for `R`-module linear maps. -/
theorem five_lemma {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type u}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
    [AddCommGroup A₅] [Module R A₅]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
    [AddCommGroup B₅] [Module R B₅]
    {a₁ : A₁ →ₗ[R] A₂} {a₂ : A₂ →ₗ[R] A₃} {a₃ : A₃ →ₗ[R] A₄}
    {a₄ : A₄ →ₗ[R] A₅} {b₁ : B₁ →ₗ[R] B₂} {b₂ : B₂ →ₗ[R] B₃}
    {b₃ : B₃ →ₗ[R] B₄} {b₄ : B₄ →ₗ[R] B₅}
    {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    {f₄ : A₄ →ₗ[R] B₄} {f₅ : A₅ →ₗ[R] B₅}
    (ha₂ : Function.Exact a₁ a₂) (ha₃ : Function.Exact a₂ a₃)
    (ha₄ : Function.Exact a₃ a₄) (hb₂ : Function.Exact b₁ b₂)
    (hb₃ : Function.Exact b₂ b₃) (hb₄ : Function.Exact b₃ b₄)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x)) (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x)) (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄) (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h4 : f₄ (a₃ x) = 0 := by rw [hc₃ x, hx, map_zero]
    have ha3x : a₃ x = 0 := hf₄.1 (by rw [h4, map_zero])
    obtain ⟨y, hy⟩ := (ha₃ x).mp ha3x
    have hb2y : b₂ (f₂ y) = 0 := by rw [← hc₂ y, hy, hx]
    obtain ⟨z, hz⟩ := (hb₂ (f₂ y)).mp hb2y
    obtain ⟨w, rfl⟩ := hf₁ z
    have hfy : f₂ (a₁ w) = f₂ y := by rw [hc₁ w, hz]
    have haw : a₁ w = y := hf₂.1 hfy
    rw [← hy, ← haw]
    exact (ha₂ (a₁ w)).mpr ⟨w, rfl⟩
  · intro y
    obtain ⟨x₄, hx₄⟩ := hf₄.2 (b₃ y)
    have h5 : f₅ (a₄ x₄) = 0 := by
      rw [hc₄ x₄, hx₄]
      exact (hb₄ (b₃ y)).mpr ⟨y, rfl⟩
    have ha4x : a₄ x₄ = 0 := hf₅ (by rw [h5, map_zero])
    obtain ⟨x₃, hx₃⟩ := (ha₄ x₄).mp ha4x
    have hb3 : b₃ (y - f₃ x₃) = 0 := by rw [map_sub, ← hc₃ x₃, hx₃, hx₄, sub_self]
    obtain ⟨y₂, hy₂⟩ := (hb₃ (y - f₃ x₃)).mp hb3
    obtain ⟨x₂, hx₂⟩ := hf₂.2 y₂
    refine ⟨x₃ + a₂ x₂, ?_⟩
    rw [map_add, hc₂ x₂, hx₂, hy₂]
    abel

/-- Shift a bounded complex right by `1`, placing `PUnit` in degree `0`. -/
@[expose]
def shift1 {N : ℕ} (C : BoundedComplex R N) : BoundedComplex R (N + 1) where
  obj
    | 0 => PUnit
    | q + 1 => C.obj q
  addCommGroup
    | 0 => inferInstance
    | q + 1 => C.addCommGroup q
  module
    | 0 => inferInstance
    | q + 1 => C.module q
  d
    | 0 => 0
    | q + 1 => C.d q
  d_comp_d
    | 0, _ => by simp
    | q + 1, x => C.d_comp_d q x
  vanish
    | 0, h => by omega
    | q + 1, h => C.vanish q (by omega)

@[simp]
lemma shift1_d_zero {N : ℕ} (C : BoundedComplex R N) : C.shift1.d 0 = 0 := rfl

@[simp]
lemma shift1_d_succ {N : ℕ} (C : BoundedComplex R N) (q : ℕ) :
    C.shift1.d (q + 1) = C.d q := rfl

/-- Degree-0 cohomology of `shift1 C` is trivial. -/
lemma subsingleton_cohom_shift1_zero {N : ℕ} (C : BoundedComplex R N) :
    Subsingleton (C.shift1.cohom 0) := by
  have _ : Subsingleton (C.shift1.obj 0) := inferInstanceAs (Subsingleton PUnit)
  exact inferInstance

/-- Degree-`(q + 1)` cohomology of `shift1 C` is canonically isomorphic to `H^q(C)`. -/
@[expose]
def cohomShift1SuccEquiv {N : ℕ} (C : BoundedComplex R N) (q : ℕ) :
    C.shift1.cohom (q + 1) ≃ₗ[R] C.cohom q :=
  Submodule.quotEquivOfEq (C.shift1.bdry (q + 1)) (C.bdry q) (by
    cases q with
    | zero =>
      refine Submodule.ext fun ⟨x, hx⟩ ↦ ?_
      change (⟨x, hx⟩ : LinearMap.ker (C.shift1.d 1)) ∈ C.shift1.bdry 1 ↔
        (⟨x, hx⟩ : LinearMap.ker (C.d 0)) ∈ C.bdry 0
      rw [mem_bdry_succ, bdry_zero, Submodule.mem_bot, shift1_d_zero]
      simp only [LinearMap.zero_apply, exists_const, Subtype.ext_iff, ZeroMemClass.coe_zero]
      exact eq_comm
    | succ q => rfl)

/-- Shift a morphism right by `1`. -/
@[expose]
def Hom.shift1 {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    (φ : Hom C₁ C₂) : Hom C₁.shift1 C₂.shift1 where
  f
    | 0 => 0
    | q + 1 => φ.f q
  comm
    | 0, x => by
      simp only [shift1_d_zero, LinearMap.zero_apply]
      exact (map_zero (φ.f 0)).symm
    | q + 1, x => φ.comm q x

@[simp]
lemma Hom.shift1_f_zero {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} (φ : Hom C₁ C₂) (x : C₁.shift1.obj 0) :
    φ.shift1.f 0 x = 0 := rfl

@[simp]
lemma Hom.shift1_f_succ {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} (φ : Hom C₁ C₂) (q : ℕ) (x : C₁.obj q) :
    φ.shift1.f (q + 1) x = φ.f q x := rfl

lemma cohomMap_shift1_succ {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} (φ : Hom C₁ C₂) (q : ℕ) (x : C₁.shift1.cohom (q + 1)) :
    C₂.cohomShift1SuccEquiv q (cohomMap φ.shift1 (q + 1) x) =
      cohomMap φ q (C₁.cohomShift1SuccEquiv q x) := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma isQuasiIso_shift1_iff {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁}
    {C₂ : BoundedComplex R N₂} (φ : Hom C₁ C₂) :
    IsQuasiIso φ.shift1 ↔ IsQuasiIso φ := by
  constructor
  · intro h q
    have heq : cohomMap φ q =
        (C₂.cohomShift1SuccEquiv q).toLinearMap.comp
          ((cohomMap φ.shift1 (q + 1)).comp (C₁.cohomShift1SuccEquiv q).symm.toLinearMap) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cohomMap_shift1_succ,
        LinearEquiv.apply_symm_apply]
    rw [heq]
    exact (C₂.cohomShift1SuccEquiv q).bijective.comp
      ((h (q + 1)).comp (C₁.cohomShift1SuccEquiv q).symm.bijective)
  · intro h q
    cases q with
    | zero =>
      have _ : Subsingleton (C₁.shift1.cohom 0) := subsingleton_cohom_shift1_zero C₁
      have _ : Subsingleton (C₂.shift1.cohom 0) := subsingleton_cohom_shift1_zero C₂
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | succ q =>
      have heq : cohomMap φ.shift1 (q + 1) =
          (C₂.cohomShift1SuccEquiv q).symm.toLinearMap.comp
            ((cohomMap φ q).comp (C₁.cohomShift1SuccEquiv q).toLinearMap) := by
        apply LinearMap.ext
        intro x
        apply (C₂.cohomShift1SuccEquiv q).injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cohomMap_shift1_succ,
          LinearEquiv.apply_symm_apply]
      rw [heq]
      exact (C₂.cohomShift1SuccEquiv q).symm.bijective.comp
        ((h q).comp (C₁.cohomShift1SuccEquiv q).bijective)

end BoundedComplex

/-! ### 3. Flatness in Short Exact Sequences and Flat Base Change of Bounded Complexes -/

section FlatBaseChange

variable {R : Type u} [CommRing R]

/-- In a short exact sequence `0 → A → B → C → 0` with `C` flat, tensoring on the left with
any `R`-module `M` preserves injectivity of `A → B`. -/
theorem lTensor_injective_of_shortExact_of_flat_right
    {A B C M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
    {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    [Module.Flat R C] :
    Function.Injective (i.lTensor M) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let F := M →₀ R
  let π : F →ₗ[R] M := Finsupp.linearCombination R id
  have hπ_surj : Function.Surjective π := fun m ↦
    ⟨Finsupp.single m 1, by
      dsimp only [π]
      rw [Finsupp.linearCombination_single, one_smul, id]⟩
  let K := LinearMap.ker π
  let j : K →ₗ[R] F := K.subtype
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective A hπ_surj x
  have hπBy : (π.rTensor B) ((i.lTensor F) y) = 0 := by
    have hcomm : (π.rTensor B).comp (i.lTensor F) = (i.lTensor M).comp (π.rTensor A) := by
      ext m a
      simp
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hx]
  have hex_B := _root_.rTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ_surj
  obtain ⟨z, hz⟩ := (hex_B ((i.lTensor F) y)).mp hπBy
  have hjCz : (j.rTensor C) ((p.lTensor K) z) = 0 := by
    have hcomm1 : (j.rTensor C).comp (p.lTensor K) = (p.lTensor F).comp (j.rTensor B) := by
      ext k b
      simp
    rw [← LinearMap.comp_apply, hcomm1, LinearMap.comp_apply, hz, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]
    have hpi : p.comp i = 0 := by
      ext a
      exact (hex (i a)).mpr ⟨a, rfl⟩
    rw [hpi, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hpKz : (p.lTensor K) z = 0 :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := C) j Subtype.val_injective)
      (by rw [hjCz, map_zero])
  have hex_K := _root_.lTensor_exact K hex hp
  obtain ⟨w, hw⟩ := (hex_K z).mp hpKz
  have hF_eq : (i.lTensor F) ((j.rTensor A) w) = (i.lTensor F) y := by
    have hcomm2 : (i.lTensor F).comp (j.rTensor A) = (j.rTensor B).comp (i.lTensor K) := by
      ext k a
      simp
    rw [← LinearMap.comp_apply, hcomm2, LinearMap.comp_apply, hw, hz]
  have hy_eq : (j.rTensor A) w = y :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := F) i hi) hF_eq
  rw [← hy_eq, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hπj : π.comp j = 0 := by
    ext ⟨v, hv⟩
    exact hv
  rw [hπj, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- In a short exact sequence `0 → A → B → C → 0` with `B` and `C` flat, `A` is flat. -/
theorem flat_of_shortExact_of_flat
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    [Module.Flat R B] [Module.Flat R C] :
    Module.Flat R A := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have hcomm : (i.lTensor R).comp (I.subtype.rTensor A) =
      (I.subtype.rTensor B).comp (i.lTensor I) := by
    ext n a
    simp
  have h1 : Function.Injective (I.subtype.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  have h2 : Function.Injective (i.lTensor I) :=
    lTensor_injective_of_shortExact_of_flat_right hi hp hex
  have hcomp : Function.Injective ((i.lTensor R).comp (I.subtype.rTensor A)) := by
    rw [hcomm]
    exact h1.comp h2
  exact Function.Injective.of_comp hcomp

/-- Base change of a bounded complex `C` along an `R`-algebra `S`. -/
@[expose]
noncomputable def BoundedComplex.baseChange {N : ℕ} (C : BoundedComplex R N)
    (S : Type u) [CommRing S] [Algebra R S] : BoundedComplex S N where
  obj q := S ⊗[R] C.obj q
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := (C.d q).baseChange S
  d_comp_d q x := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have h0 : (C.d (q + 1)).comp (C.d q) = 0 := by
      ext y
      exact C.d_comp_d q y
    rw [h0, LinearMap.baseChange_zero, LinearMap.zero_apply]
  vanish q hq := by
    have _ : Subsingleton (C.obj q) := C.vanish q hq
    exact inferInstance

/-- Base change of a finite free module `Fin m → R` along `R → S` is `Fin m → S`. -/
private noncomputable def baseChangeFinEquiv (S : Type u) [CommRing S] [Algebra R S] (m : ℕ) :
    (S ⊗[R] (Fin m → R)) ≃ₗ[S] (Fin m → S) := by
  let toF : (S ⊗[R] (Fin m → R)) →ₗ[S] (Fin m → S) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s ↦
          { toFun := fun f i ↦ s * algebraMap R S (f i)
            map_add' := fun f g ↦ by ext i; simp [mul_add]
            map_smul' := fun r f ↦ by ext i; simp [Algebra.smul_def]; ring }
        map_add' := fun s₁ s₂ ↦ by ext f i; simp [add_mul]
        map_smul' := fun s₁ s₂ ↦ by ext f i; simp [smul_eq_mul, mul_assoc] }
  let invF : (Fin m → S) →ₗ[S] (S ⊗[R] (Fin m → R)) :=
    { toFun := fun g ↦ ∑ i : Fin m, g i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun g₁ g₂ ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext
    intro g
    ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, toF, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, Finset.sum_apply,
      TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro s f
    simp only [LinearMap.restrictScalars_comp, LinearMap.restrictScalars_id,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.restrictScalars_apply, toF, invF,
      TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hf : f = ∑ i : Fin m, f i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hf]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]

/-- **Universal-coefficient base change for bounded flat complexes with free cohomology**:
if `C : BoundedComplex R N` has flat terms and each `H^q(C)` is finite free (`Fin (d q) → R`),
then for every `R`-algebra `S`, `H^q(C ⊗_R S) ≃ₗ[S] (Fin (d q) → S)`. -/
theorem BoundedComplex.nonempty_cohom_baseChange_equiv {N : ℕ} (C : BoundedComplex R N)
    (hflat : ∀ q, Module.Flat R (C.obj q))
    (d : ℕ → ℕ) (hfree : ∀ q, Nonempty (C.cohom q ≃ₗ[R] (Fin (d q) → R)))
    (S : Type u) [CommRing S] [Algebra R S] (q : ℕ) :
    Nonempty ((C.baseChange S).cohom q ≃ₗ[S] (Fin (d q) → S)) := by
  -- Step 1: by downward induction from `N` to `0`, `B^q` and `Z^q` are flat.
  have hBZ_flat : ∀ k : ℕ, k ≤ N →
      Module.Flat R (LinearMap.ker (C.d (N - k))) ∧
      Module.Flat R (C.bdry (N - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have _ : Subsingleton (C.obj N) := C.vanish N le_rfl
      have eZ : LinearMap.ker (C.d N) ≃ₗ[R] (Fin 0 → R) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
      have eB : C.bdry N ≃ₗ[R] (Fin 0 → R) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
      exact ⟨Module.Flat.of_linearEquiv eZ, Module.Flat.of_linearEquiv eB⟩
    | succ k ih =>
      intro hk
      let q' : ℕ := N - (k + 1)
      have hq'_succ : q' + 1 = N - k := by omega
      have hB_next : Module.Flat R (C.bdry (q' + 1)) := by
        rw [hq'_succ]
        exact (ih (by omega)).2
      -- Exact sequence `0 → Z^{q'} → C^{q'} → B^{q' + 1} → 0`.
      let p : C.obj q' →ₗ[R] C.bdry (q' + 1) :=
        ((C.d q').codRestrict (LinearMap.ker (C.d (q' + 1))) (C.d_comp_d q')).rangeRestrict
      have hp_surj : Function.Surjective p := fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
      have hex_Z : Function.Exact (LinearMap.ker (C.d q')).subtype p := by
        intro x
        constructor
        · intro hx
          have h0 : C.d q' x = 0 := congrArg (fun v : C.bdry (q' + 1) ↦ v.1.1) hx
          exact ⟨⟨x, h0⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact Subtype.ext (Subtype.ext hy)
      have _ : Module.Flat R (C.obj q') := hflat q'
      have _ : Module.Flat R (LinearMap.ker (C.d q')) :=
        flat_of_shortExact_of_flat Subtype.val_injective hp_surj hex_Z
      -- Split exact sequence `0 → B^{q'} → Z^{q'} → H^{q'} → 0` (`H^{q'}` is free!).
      obtain ⟨eH⟩ := hfree q'
      let liftBase : Fin (d q') → LinearMap.ker (C.d q') := fun i ↦
        (Submodule.Quotient.mk_surjective (C.bdry q')
          (eH.symm (Pi.single i (1 : R)))).choose
      let s : (Fin (d q') → R) →ₗ[R] LinearMap.ker (C.d q') :=
        (Finsupp.linearCombination R liftBase).comp
          (Finsupp.linearEquivFunOnFinite R R (Fin (d q'))).symm.toLinearMap
      have hs_sec : (eH.toLinearMap.comp (Submodule.mkQ (C.bdry q'))).comp s = LinearMap.id := by
        apply LinearMap.ext
        intro v
        have hv : v = ∑ i : Fin (d q'), v i • Pi.single i (1 : R) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        dsimp only [s]
        have hsingle : (Finsupp.linearEquivFunOnFinite R R (Fin (d q'))).symm
            (Pi.single i (1 : R)) = Finsupp.single i (1 : R) := by
          ext j
          simp [Finsupp.single_apply]
        change eH ((C.bdry q').mkQ (Finsupp.linearCombination R liftBase
          ((Finsupp.linearEquivFunOnFinite R R (Fin (d q'))).symm (Pi.single i (1 : R))))) =
            Pi.single i (1 : R)
        rw [hsingle, Finsupp.linearCombination_single, one_smul]
        change eH (Submodule.Quotient.mk (liftBase i)) = Pi.single i (1 : R)
        rw [(Submodule.Quotient.mk_surjective (C.bdry q')
          (eH.symm (Pi.single i (1 : R)))).choose_spec]
        exact eH.apply_symm_apply _
      let sec : C.cohom q' →ₗ[R] LinearMap.ker (C.d q') := s.comp eH.toLinearMap
      have hsec_mkQ : (Submodule.mkQ (C.bdry q')).comp sec = LinearMap.id := by
        apply LinearMap.ext
        intro x
        apply eH.injective
        have := LinearMap.congr_fun hs_sec (eH x)
        simpa [sec] using this
      let retr : LinearMap.ker (C.d q') →ₗ[R] C.bdry q' :=
        (LinearMap.id - sec.comp (Submodule.mkQ (C.bdry q'))).codRestrict (C.bdry q') fun z ↦ by
          rw [← Submodule.Quotient.mk_eq_zero]
          have h := LinearMap.congr_fun hsec_mkQ (Submodule.mkQ (C.bdry q') z)
          simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
          change Submodule.mkQ (C.bdry q') (z - sec (Submodule.mkQ (C.bdry q') z)) = 0
          rw [map_sub]
          have h' : Submodule.mkQ (C.bdry q') (sec (Submodule.mkQ (C.bdry q') z)) =
              Submodule.mkQ (C.bdry q') z := h
          rw [h', sub_self]
      have hretr : retr.comp (C.bdry q').subtype = LinearMap.id := by
        apply LinearMap.ext
        rintro ⟨z, hz⟩
        apply Subtype.ext
        change z - sec (Submodule.mkQ (C.bdry q') z) = z
        have : Submodule.mkQ (C.bdry q') z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
        rw [this, map_zero, sub_zero]
      exact ⟨inferInstance, Module.Flat.of_retract (C.bdry q').subtype retr hretr⟩
  -- Extract flatness of `Z^q` and `B^q` for all `q : ℕ`.
  have hZ_flat_all (j : ℕ) : Module.Flat R (LinearMap.ker (C.d j)) := by
    by_cases hj : j ≤ N
    · have := (hBZ_flat (N - j) (Nat.sub_le N j)).1
      rwa [Nat.sub_sub_self hj] at this
    · have _ : Subsingleton (C.obj j) := C.vanish j (by omega)
      have e0 : LinearMap.ker (C.d j) ≃ₗ[R] (Fin 0 → R) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
      exact Module.Flat.of_linearEquiv e0
  have hB_flat_all (j : ℕ) : Module.Flat R (C.bdry j) := by
    by_cases hj : j ≤ N
    · have := (hBZ_flat (N - j) (Nat.sub_le N j)).2
      rwa [Nat.sub_sub_self hj] at this
    · have _ : Subsingleton (C.obj j) := C.vanish j (by omega)
      have e0 : C.bdry j ≃ₗ[R] (Fin 0 → R) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
      exact Module.Flat.of_linearEquiv e0
  -- Step 2: tensoring the two short exact sequences with `S` stays exact.
  have _ : Module.Flat R (C.bdry (q + 1)) := hB_flat_all (q + 1)
  have _ : Module.Flat R (C.bdry q) := hB_flat_all q
  have _ : Module.Flat R (LinearMap.ker (C.d q)) := hZ_flat_all q
  -- Identify `ker ((C.d q).baseChange S)` with `S ⊗_R Z^q`.
  let p_q : C.obj q →ₗ[R] C.bdry (q + 1) :=
    ((C.d q).codRestrict (LinearMap.ker (C.d (q + 1))) (C.d_comp_d q)).rangeRestrict
  have hpq_surj : Function.Surjective p_q := fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
  have hex_Zq : Function.Exact (LinearMap.ker (C.d q)).subtype p_q := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, congrArg (fun v : C.bdry (q + 1) ↦ v.1.1) hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact Subtype.ext (Subtype.ext hy)
  let inclB : C.bdry (q + 1) →ₗ[R] C.obj (q + 1) :=
    (LinearMap.ker (C.d (q + 1))).subtype.comp (C.bdry (q + 1)).subtype
  have hfac : C.d q = inclB.comp p_q := by
    ext x
    rfl
  -- Show `inclB.baseChange S` is injective (composition of two injections with flat cokernels).
  have hinclB_inj : Function.Injective (inclB.baseChange S) := by
    have h1 : Function.Injective ((C.bdry (q + 1)).subtype.lTensor S) := by
      obtain ⟨eH1⟩ := hfree (q + 1)
      have _ : Module.Flat R (C.cohom (q + 1)) := Module.Flat.of_linearEquiv eH1
      exact lTensor_injective_of_shortExact_of_flat_right Subtype.val_injective
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    have h2 : Function.Injective ((LinearMap.ker (C.d (q + 1))).subtype.lTensor S) := by
      let p1 : C.obj (q + 1) →ₗ[R] C.bdry (q + 2) :=
        ((C.d (q + 1)).codRestrict (LinearMap.ker (C.d (q + 2)))
          (C.d_comp_d (q + 1))).rangeRestrict
      have _ : Module.Flat R (C.bdry (q + 2)) := hB_flat_all (q + 2)
      have hex1 : Function.Exact (LinearMap.ker (C.d (q + 1))).subtype p1 := by
        intro x
        constructor
        · intro hx
          exact ⟨⟨x, congrArg (fun v : C.bdry (q + 2) ↦ v.1.1) hx⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact Subtype.ext (Subtype.ext hy)
      exact lTensor_injective_of_shortExact_of_flat_right Subtype.val_injective
        (fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩) hex1
    have hcomp_lin : (inclB.baseChange S).restrictScalars R =
        ((LinearMap.ker (C.d (q + 1))).subtype.lTensor S).comp
          ((C.bdry (q + 1)).subtype.lTensor S) := by
      ext s b
      simp [inclB]
    have hcomp_eq : (inclB.baseChange S : _ → _) =
        (((LinearMap.ker (C.d (q + 1))).subtype.lTensor S).comp
          ((C.bdry (q + 1)).subtype.lTensor S) : _ → _) :=
      congrArg DFunLike.coe hcomp_lin
    rw [hcomp_eq]
    exact h2.comp h1
  have hZ_inj : Function.Injective ((LinearMap.ker (C.d q)).subtype.baseChange S) :=
    lTensor_injective_of_shortExact_of_flat_right Subtype.val_injective hpq_surj hex_Zq
  have hZ_exact : Function.Exact ((LinearMap.ker (C.d q)).subtype.baseChange S)
      ((C.d q).baseChange S) := by
    intro y
    have h1 := _root_.lTensor_exact S hex_Zq hpq_surj y
    constructor
    · intro hy
      have hpy : (p_q.baseChange S) y = 0 := hinclB_inj (by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← hfac, hy, map_zero])
      exact h1.mp hpy
    · intro hy
      have hpy : (p_q.baseChange S) y = 0 := h1.mpr hy
      rw [hfac, LinearMap.baseChange_comp, LinearMap.comp_apply, hpy, map_zero]
  -- Equivalence `eZ : S ⊗_R Z^q ≃ₗ[S] ker ((C.d q).baseChange S)`.
  let toKer : (S ⊗[R] LinearMap.ker (C.d q)) →ₗ[S] LinearMap.ker ((C.baseChange S).d q) :=
    ((LinearMap.ker (C.d q)).subtype.baseChange S).codRestrict
      (LinearMap.ker ((C.baseChange S).d q)) fun z ↦ (hZ_exact _).mpr ⟨z, rfl⟩
  have htoKer_bij : Function.Bijective toKer := by
    refine ⟨fun x y hxy ↦ hZ_inj (congrArg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨z, hz⟩ := (hZ_exact y).mp hy
    exact ⟨z, Subtype.ext hz⟩
  let eZ : (S ⊗[R] LinearMap.ker (C.d q)) ≃ₗ[S] LinearMap.ker ((C.baseChange S).d q) :=
    LinearEquiv.ofBijective toKer htoKer_bij
  -- Map `S ⊗_R Z^q →ₗ[S] S ⊗_R H^q(C)` via `mkQ.baseChange S` has kernel `eZ⁻¹(bdry q)`.
  let qMap : LinearMap.ker ((C.baseChange S).d q) →ₗ[S] (S ⊗[R] C.cohom q) :=
    ((Submodule.mkQ (C.bdry q)).baseChange S).comp eZ.symm.toLinearMap
  have hqMap_surj : Function.Surjective qMap :=
    (LinearMap.lTensor_surjective S (Submodule.mkQ_surjective (C.bdry q))).comp
      eZ.symm.surjective
  have hqMap_ker : LinearMap.ker qMap = (C.baseChange S).bdry q := by
    ext ⟨y, hy⟩
    rw [LinearMap.mem_ker]
    have hex_H := _root_.lTensor_exact S (LinearMap.exact_subtype_mkQ (C.bdry q))
      (Submodule.mkQ_surjective (C.bdry q))
    change ((Submodule.mkQ (C.bdry q)).lTensor S) (eZ.symm ⟨y, hy⟩) = 0 ↔
      ⟨y, hy⟩ ∈ (C.baseChange S).bdry q
    rw [hex_H]
    cases q with
    | zero =>
      have hw_zero : ∀ w : S ⊗[R] C.bdry 0, w = 0 := fun w ↦ by
        refine TensorProduct.inductionOn (motive := fun w ↦ w = 0) w (fun s ⟨z, hmem⟩ ↦ ?_)
          (fun _ _ h1 h2 ↦ by rw [h1, h2, add_zero])
        have hz : (⟨z, hmem⟩ : C.bdry 0) = 0 := Subtype.ext (by
          rw [BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem
          exact hmem)
        rw [hz, TensorProduct.tmul_zero]
      constructor
      · rintro ⟨w, hw⟩
        rw [hw_zero w, map_zero] at hw
        have h0 : (⟨y, hy⟩ : LinearMap.ker ((C.baseChange S).d 0)) = 0 := by
          have := congrArg eZ hw.symm
          simpa using this
        rw [BoundedComplex.bdry_zero, Submodule.mem_bot]
        exact h0
      · intro hmem
        rw [BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem
        refine ⟨0, ?_⟩
        rw [map_zero, hmem, map_zero]
    | succ q' =>
      rw [BoundedComplex.mem_bdry_succ]
      constructor
      · rintro ⟨w, hw⟩
        let p_prev : C.obj q' →ₗ[R] C.bdry (q' + 1) :=
          ((C.d q').codRestrict (LinearMap.ker (C.d (q' + 1))) (C.d_comp_d q')).rangeRestrict
        obtain ⟨u, hu⟩ :=
          LinearMap.lTensor_surjective S (fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩ :
            Function.Surjective p_prev) w
        change (p_prev.baseChange S) u = w at hu
        change ((C.bdry (q' + 1)).subtype.baseChange S) w = eZ.symm ⟨y, hy⟩ at hw
        refine ⟨u, ?_⟩
        change ((C.d q').baseChange S) u = y
        have hcomp : ((C.d q').baseChange S) u =
            ((LinearMap.ker (C.d (q' + 1))).subtype.baseChange S)
              (((C.bdry (q' + 1)).subtype.baseChange S) w) := by
          rw [← hu]
          have hmap : (C.d q') = ((LinearMap.ker (C.d (q' + 1))).subtype.comp
              ((C.bdry (q' + 1)).subtype.comp p_prev)) := rfl
          conv_lhs => rw [hmap]
          simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
        rw [hcomp, hw]
        exact congrArg Subtype.val (eZ.apply_symm_apply ⟨y, hy⟩)
      · rintro ⟨u, hu⟩
        let p_prev : C.obj q' →ₗ[R] C.bdry (q' + 1) :=
          ((C.d q').codRestrict (LinearMap.ker (C.d (q' + 1))) (C.d_comp_d q')).rangeRestrict
        refine ⟨(p_prev.baseChange S) u, ?_⟩
        apply eZ.injective
        rw [eZ.apply_symm_apply]
        apply Subtype.ext
        have hmap : (C.d q') = ((LinearMap.ker (C.d (q' + 1))).subtype.comp
            ((C.bdry (q' + 1)).subtype.comp p_prev)) := rfl
        change ((LinearMap.ker (C.d (q' + 1))).subtype.baseChange S)
          (((C.bdry (q' + 1)).subtype.baseChange S) ((p_prev.baseChange S) u)) = y
        change ((C.d q').baseChange S) u = y at hu
        rw [← hu]
        conv_rhs => rw [hmap]
        simp only [LinearMap.baseChange_comp]
        rfl
  -- Assemble `H^q(C ⊗_R S) ≃ₗ[S] S ⊗_R H^q(C) ≃ₗ[S] (Fin (d q) → S)`.
  let eCoh : (C.baseChange S).cohom q ≃ₗ[S] (S ⊗[R] C.cohom q) :=
    (Submodule.quotEquivOfEq _ _ hqMap_ker.symm).trans
      (qMap.quotKerEquivOfSurjective hqMap_surj)
  obtain ⟨eH⟩ := hfree q
  exact ⟨eCoh.trans ((LinearEquiv.baseChange R S _ _ eH).trans
    (baseChangeFinEquiv S (d q)))⟩

end FlatBaseChange

end AlgebraicGeometry
