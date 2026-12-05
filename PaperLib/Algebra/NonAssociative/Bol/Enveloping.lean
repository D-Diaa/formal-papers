module

public import PaperLib.Algebra.NonAssociative.Bol.Basic
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lie Triple System Enveloping Algebras, Invariant Forms, and Skew Derivations

Algebraic theory of derivation and inner-derivation enveloping Lie algebras of a Lie triple system,
canonical invariant symmetric bilinear forms on the standard enveloping Lie algebra, and the
$\Phi$-form exact sequence for derivations of a quadratic Lie triple system:

1. **Derivation and inner-derivation Lie subalgebras**: `PaperLib.LinearMap.ltsDerivSubalgebra`,
   `PaperLib.LinearMap.ltsTensorMap`, `PaperLib.LinearMap.ltsInnerSubalgebra`,
   `PaperLib.LinearMap.ltsInnerSubalgebra_eq_lieSpan`,
   `PaperLib.LinearMap.ltsInnerSubalgebra_le_ltsDerivSubalgebra`.
2. **Ambient and standard enveloping Lie algebras**: `PaperLib.LinearMap.LTSDerivEnvelopingLie`,
   `PaperLib.LinearMap.LTSEnvelopingLie`, and
   `PaperLib.LinearMap.LTSEnvelopingLie.toLTSDerivEnvelopingLie`.
3. **Canonical invariant bilinear form on `LTSEnvelopingLie`**: `PaperLib.LinearMap.ltsTensorForm`,
   `PaperLib.LinearMap.ltsInnerForm`, `PaperLib.LinearMap.ltsEnvelopeForm`, its uniqueness
   (`PaperLib.LinearMap.eq_ltsEnvelopeForm`), symmetry
   (`PaperLib.LinearMap.isSymm_ltsEnvelopeForm`), Lie invariance
   (`PaperLib.LinearMap.lieInvariant_ltsEnvelopeForm`), and nondegeneracy equivalence
   (`PaperLib.LinearMap.nondegenerate_ltsEnvelopeForm_iff`).
4. **Endomorphism symmetry, $\Phi$-forms, and the derivation exact sequence**:
   `PaperLib.LinearMap.IsEndSymm`, `PaperLib.LinearMap.IsEndSkew`,
   `PaperLib.LinearMap.phiBilinForm`, `PaperLib.LinearMap.phiLtsDerivMap`,
   `PaperLib.LinearMap.ltsDerivSkewSubmodule`,
   `PaperLib.LinearMap.exact_ltsDerivSkew_phiLtsDerivMap`,
   `PaperLib.LinearMap.quotientLtsDerivSkewEquivRange`,
   `PaperLib.LinearMap.exists_ltsDerivSkewSplitEquiv`, and
   `PaperLib.LinearMap.ltsDerivSkewSplitEquiv`.

## Main declarations

* `PaperLib.LinearMap.ltsDerivSubalgebra`, `PaperLib.LinearMap.ltsTensorMap`,
  `PaperLib.LinearMap.ltsInnerSubalgebra`, `PaperLib.LinearMap.LTSDerivEnvelopingLie`,
  `PaperLib.LinearMap.LTSEnvelopingLie`
* `PaperLib.LinearMap.ltsTensorForm`, `PaperLib.LinearMap.ltsInnerForm`,
  `PaperLib.LinearMap.ltsEnvelopeForm`, `PaperLib.LinearMap.eq_ltsEnvelopeForm`,
  `PaperLib.LinearMap.isSymm_ltsEnvelopeForm`, `PaperLib.LinearMap.lieInvariant_ltsEnvelopeForm`,
  `PaperLib.LinearMap.nondegenerate_ltsEnvelopeForm_iff`
* `PaperLib.LinearMap.IsEndSymm`, `PaperLib.LinearMap.IsEndSkew`,
  `PaperLib.LinearMap.phiBilinForm`, `PaperLib.LinearMap.phiLtsDerivMap`,
  `PaperLib.LinearMap.ltsDerivSkewSubmodule`,
  `PaperLib.LinearMap.exact_ltsDerivSkew_phiLtsDerivMap`,
  `PaperLib.LinearMap.quotientLtsDerivSkewEquivRange`,
  `PaperLib.LinearMap.ltsDerivSkewSplitEquiv`
-/

public section

open _root_.LinearMap (BilinForm IsLieTripleSystem)

namespace PaperLib.LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Derivations, Inner Derivations, and LTS Enveloping Lie Algebras -/

section LTSEnvelope

open TensorProduct

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- The Lie subalgebra of `Module.End R T` consisting of derivations of a Lie triple system
`tri`. -/
@[expose] def ltsDerivSubalgebra (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (_hT : IsLieTripleSystem tri) :
    LieSubalgebra R (Module.End R T) where
  carrier := { D : Module.End R T |
    ∀ x y z : T, D (tri x y z) = tri (D x) y z + tri x (D y) z + tri x y (D z) }
  zero_mem' x y z := by simp
  add_mem' {D₁ D₂} h₁ h₂ x y z := by
    change ∀ a b c : T, D₁ (tri a b c) = tri (D₁ a) b c + tri a (D₁ b) c + tri a b (D₁ c) at h₁
    change ∀ a b c : T, D₂ (tri a b c) = tri (D₂ a) b c + tri a (D₂ b) c + tri a b (D₂ c) at h₂
    simp only [_root_.LinearMap.add_apply, map_add]
    rw [h₁ x y z, h₂ x y z]; abel
  smul_mem' r {D} h x y z := by
    change ∀ a b c : T, D (tri a b c) = tri (D a) b c + tri a (D b) c + tri a b (D c) at h
    simp only [_root_.LinearMap.smul_apply, map_smul]
    rw [h x y z, smul_add, smul_add]
  lie_mem' {D₁ D₂} h₁ h₂ x y z := by
    change ∀ a b c : T, D₁ (tri a b c) = tri (D₁ a) b c + tri a (D₁ b) c + tri a b (D₁ c) at h₁
    change ∀ a b c : T, D₂ (tri a b c) = tri (D₂ a) b c + tri a (D₂ b) c + tri a b (D₂ c) at h₂
    have hbr : ∀ (A B : Module.End R T) (w : T), ⁅A, B⁆ w = A (B w) - B (A w) := fun _ _ _ ↦ rfl
    simp only [hbr, map_sub, _root_.LinearMap.sub_apply, h₁, h₂, map_add]; abel

theorem ltsDerivSubalgebra_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri) :
    (ltsDerivSubalgebra tri hT : Set (Module.End R T)) =
      { D : Module.End R T |
        ∀ x y z : T, D (tri x y z) = tri (D x) y z + tri x (D y) z + tri x y (D z) } := rfl

@[grind =] theorem mem_ltsDerivSubalgebra_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (hT : IsLieTripleSystem tri) {D : Module.End R T} :
    D ∈ ltsDerivSubalgebra tri hT ↔
      ∀ x y z : T, D (tri x y z) = tri (D x) y z + tri x (D y) z + tri x y (D z) := Iff.rfl

/-- Every left multiplication `ltsLeftMul tri u v` lies in `ltsDerivSubalgebra`. -/
theorem ltsLeftMul_mem_ltsDerivSubalgebra (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (u v : T) :
    ltsLeftMul tri u v ∈ ltsDerivSubalgebra tri hT := hT.2.2 u v

/-- Commutator formula for any derivation `D` of `tri` against `ltsLeftMul tri u v`. -/
theorem mem_ltsDerivSubalgebra_bracket_ltsLeftMul {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {D : Module.End R T}
    (hD : ∀ x y z : T, D (tri x y z) = tri (D x) y z + tri x (D y) z + tri x y (D z))
    (u v : T) : ⁅D, ltsLeftMul tri u v⁆ = ltsLeftMul tri (D u) v + ltsLeftMul tri u (D v) := by
  ext w
  change D (tri u v w) - tri u v (D w) = tri (D u) v w + tri u (D v) w
  rw [hD u v w]; abel

/-- Canonical tensor map `T ⊗[R] T →ₗ[R] Module.End R T` sending `u ⊗ₜ v` to
`ltsLeftMul tri u v`. -/
@[expose] def ltsTensorMap (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) : T ⊗[R] T →ₗ[R] Module.End R T :=
  TensorProduct.lift (ltsLeftMul tri)

theorem ltsTensorMap_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    ltsTensorMap tri = TensorProduct.lift (ltsLeftMul tri) := rfl

@[simp, grind =] theorem ltsTensorMap_tmul (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v : T) :
    ltsTensorMap tri (u ⊗ₜ[R] v) = ltsLeftMul tri u v := rfl

/-- The inner derivation Lie subalgebra `L(T, T)` of a Lie triple system `tri`, with underlying
submodule `_root_.LinearMap.range (ltsTensorMap tri)`. -/
@[expose] def ltsInnerSubalgebra (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri) :
    LieSubalgebra R (Module.End R T) :=
  { _root_.LinearMap.range (ltsTensorMap tri) with
    lie_mem' := by
      rintro D₁ D₂ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
      change ⁅ltsTensorMap tri t₁, ltsTensorMap tri t₂⁆ ∈
        _root_.LinearMap.range (ltsTensorMap tri)
      induction t₁ using TensorProduct.inductionOn with
      | tmul a b =>
        induction t₂ using TensorProduct.inductionOn with
        | tmul u v =>
          refine ⟨tri a b u ⊗ₜ[R] v + u ⊗ₜ[R] tri a b v, ?_⟩
          simp only [map_add, ltsTensorMap_tmul]
          exact (mem_ltsDerivSubalgebra_bracket_ltsLeftMul (hT.2.2 a b) u v).symm
        | add x y hx hy => rw [map_add, lie_add]; exact add_mem hx hy
      | add x y hx hy => rw [map_add, add_lie]; exact add_mem hx hy }

theorem ltsInnerSubalgebra_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri) :
    (ltsInnerSubalgebra tri hT : Submodule R (Module.End R T)) =
      _root_.LinearMap.range (ltsTensorMap tri) := rfl

@[simp, grind =] theorem mem_ltsInnerSubalgebra_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (hT : IsLieTripleSystem tri) {D : Module.End R T} :
    D ∈ ltsInnerSubalgebra tri hT ↔ D ∈ _root_.LinearMap.range (ltsTensorMap tri) := Iff.rfl

/-- Every `ltsLeftMul tri u v` belongs to `ltsInnerSubalgebra tri hT`. -/
theorem ltsLeftMul_mem_ltsInnerSubalgebra (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (u v : T) :
    ltsLeftMul tri u v ∈ ltsInnerSubalgebra tri hT := ⟨u ⊗ₜ[R] v, rfl⟩

/-- The underlying submodule of `ltsInnerSubalgebra` is the span of all `ltsLeftMul tri u v`. -/
theorem ltsInnerSubalgebra_toSubmodule_eq_span (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) :
    (ltsInnerSubalgebra tri hT : Submodule R (Module.End R T)) =
      Submodule.span R (Set.range fun p : T × T ↦ ltsLeftMul tri p.1 p.2) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro D ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul u v => exact Submodule.subset_span ⟨(u, v), rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨⟨u, v⟩, rfl⟩; exact ltsLeftMul_mem_ltsInnerSubalgebra tri hT u v

/-- `ltsInnerSubalgebra` equals the Lie subalgebra generated by all `ltsLeftMul tri u v`. -/
theorem ltsInnerSubalgebra_eq_lieSpan (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) :
    ltsInnerSubalgebra tri hT =
      LieSubalgebra.lieSpan R (Module.End R T) (Set.range fun p : T × T ↦ ltsLeftMul tri p.1 p.2) :=
  le_antisymm (by
      rw [← LieSubalgebra.toSubmodule_le_toSubmodule, ltsInnerSubalgebra_toSubmodule_eq_span]
      exact LieSubalgebra.submodule_span_le_lieSpan)
    (LieSubalgebra.lieSpan_le.mpr <| by rintro _ ⟨⟨u, v⟩, rfl⟩; exact ⟨u ⊗ₜ[R] v, rfl⟩)

/-- Every inner derivation of `tri` lies in `ltsDerivSubalgebra tri hT`. -/
theorem ltsInnerSubalgebra_le_ltsDerivSubalgebra (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) :
    ltsInnerSubalgebra tri hT ≤ ltsDerivSubalgebra tri hT := by
  rw [ltsInnerSubalgebra_eq_lieSpan, LieSubalgebra.lieSpan_le]
  rintro _ ⟨⟨u, v⟩, rfl⟩; exact ltsLeftMul_mem_ltsDerivSubalgebra tri hT u v

/-- Ambient enveloping Lie algebra `T ⊕ Der(T)` of a Lie triple system `tri`. -/
@[ext] structure LTSDerivEnvelopingLie (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) where
  /-- Vector part in `T`. -/
  vec : T
  /-- Derivation part in `ltsDerivSubalgebra tri hT`. -/
  deriv : ltsDerivSubalgebra tri hT

namespace LTSDerivEnvelopingLie

variable {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {hT : IsLieTripleSystem tri}

instance : Zero (LTSDerivEnvelopingLie tri hT) := ⟨⟨0, 0⟩⟩

instance : Inhabited (LTSDerivEnvelopingLie tri hT) := ⟨0⟩

instance : Add (LTSDerivEnvelopingLie tri hT) := ⟨fun a b ↦ ⟨a.vec + b.vec, a.deriv + b.deriv⟩⟩

instance : Neg (LTSDerivEnvelopingLie tri hT) := ⟨fun a ↦ ⟨-a.vec, -a.deriv⟩⟩

instance : Sub (LTSDerivEnvelopingLie tri hT) := ⟨fun a b ↦ ⟨a.vec - b.vec, a.deriv - b.deriv⟩⟩

instance : SMul ℕ (LTSDerivEnvelopingLie tri hT) := ⟨fun n a ↦ ⟨n • a.vec, n • a.deriv⟩⟩

instance : SMul ℤ (LTSDerivEnvelopingLie tri hT) := ⟨fun n a ↦ ⟨n • a.vec, n • a.deriv⟩⟩

instance : SMul R (LTSDerivEnvelopingLie tri hT) := ⟨fun r a ↦ ⟨r • a.vec, r • a.deriv⟩⟩

instance instAddCommGroup : AddCommGroup (LTSDerivEnvelopingLie tri hT) :=
  Function.Injective.addCommGroup
    (fun a : LTSDerivEnvelopingLie tri hT ↦ (a.vec, a.deriv))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (LTSDerivEnvelopingLie tri hT) :=
  Function.Injective.module R
    ⟨⟨fun a : LTSDerivEnvelopingLie tri hT ↦ (a.vec, a.deriv), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)

/-- Lie bracket `[(x₁, D₁), (x₂, D₂)] = (D₁ x₂ - D₂ x₁, [D₁, D₂] + L(x₁, x₂))`. -/
instance instBracket : Bracket (LTSDerivEnvelopingLie tri hT) (LTSDerivEnvelopingLie tri hT) where
  bracket a b :=
    ⟨a.deriv.1 b.vec - b.deriv.1 a.vec,
     ⁅a.deriv, b.deriv⁆ +
       ⟨ltsLeftMul tri a.vec b.vec, ltsLeftMul_mem_ltsDerivSubalgebra tri hT _ _⟩⟩

@[simp, grind =] theorem zero_vec : (0 : LTSDerivEnvelopingLie tri hT).vec = 0 := rfl

@[simp, grind =] theorem zero_deriv : (0 : LTSDerivEnvelopingLie tri hT).deriv = 0 := rfl

@[simp, grind =] theorem add_vec (a b : LTSDerivEnvelopingLie tri hT) :
    (a + b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem add_deriv (a b : LTSDerivEnvelopingLie tri hT) :
    (a + b).deriv = a.deriv + b.deriv := rfl

@[simp, grind =] theorem neg_vec (a : LTSDerivEnvelopingLie tri hT) : (-a).vec = -a.vec := rfl

@[simp, grind =] theorem neg_deriv (a : LTSDerivEnvelopingLie tri hT) :
    (-a).deriv = -a.deriv := rfl

@[simp, grind =] theorem sub_vec (a b : LTSDerivEnvelopingLie tri hT) :
    (a - b).vec = a.vec - b.vec := rfl

@[simp, grind =] theorem sub_deriv (a b : LTSDerivEnvelopingLie tri hT) :
    (a - b).deriv = a.deriv - b.deriv := rfl

@[simp, grind =] theorem smul_vec (r : R) (a : LTSDerivEnvelopingLie tri hT) :
    (r • a).vec = r • a.vec := rfl

@[simp, grind =] theorem smul_deriv (r : R) (a : LTSDerivEnvelopingLie tri hT) :
    (r • a).deriv = r • a.deriv := rfl

@[simp, grind =] theorem lie_vec (a b : LTSDerivEnvelopingLie tri hT) :
    ⁅a, b⁆.vec = a.deriv.1 b.vec - b.deriv.1 a.vec := rfl

@[simp, grind =] theorem lie_deriv (a b : LTSDerivEnvelopingLie tri hT) :
    (⁅a, b⁆.deriv : Module.End R T) = ⁅a.deriv.1, b.deriv.1⁆ + ltsLeftMul tri a.vec b.vec := rfl

/-- `LieRing` instance on `LTSDerivEnvelopingLie`. -/
instance instLieRing : LieRing (LTSDerivEnvelopingLie tri hT) where
  add_lie a b c := by
    ext : 1
    · simp [map_add]; abel
    · refine Subtype.ext ?_
      change ⁅a.deriv.1 + b.deriv.1, c.deriv.1⁆ + ltsLeftMul tri (a.vec + b.vec) c.vec =
        (⁅a.deriv.1, c.deriv.1⁆ + ltsLeftMul tri a.vec c.vec) +
          (⁅b.deriv.1, c.deriv.1⁆ + ltsLeftMul tri b.vec c.vec)
      simp only [add_lie, map_add, _root_.LinearMap.add_apply]; abel
  lie_add a b c := by
    ext : 1
    · simp [map_add]; abel
    · refine Subtype.ext ?_
      change ⁅a.deriv.1, b.deriv.1 + c.deriv.1⁆ + ltsLeftMul tri a.vec (b.vec + c.vec) =
        (⁅a.deriv.1, b.deriv.1⁆ + ltsLeftMul tri a.vec b.vec) +
          (⁅a.deriv.1, c.deriv.1⁆ + ltsLeftMul tri a.vec c.vec)
      simp only [lie_add, map_add]; abel
  lie_self a := by
    ext : 1
    · simp
    · refine Subtype.ext ?_
      change ⁅a.deriv.1, a.deriv.1⁆ + ltsLeftMul tri a.vec a.vec = 0
      rw [lie_self, zero_add]
      ext w; exact hT.1 a.vec w
  leibniz_lie a b c := by
    ext : 1
    · simp only [lie_vec, add_vec, lie_deriv, _root_.LinearMap.add_apply, map_sub, ltsLeftMul_apply]
      have hbr : ∀ (D₁ D₂ : Module.End R T) (w : T), ⁅D₁, D₂⁆ w = D₁ (D₂ w) - D₂ (D₁ w) :=
        fun _ _ _ ↦ rfl
      simp only [hbr]
      have h0 := hT.2.1 a.vec b.vec c.vec
      rw [hT.swap_left a.vec c.vec b.vec] at h0
      have htri : tri b.vec c.vec a.vec = tri a.vec c.vec b.vec - tri a.vec b.vec c.vec :=
        sub_eq_zero.mp (by rw [← h0]; abel)
      rw [htri]
      abel
    · refine Subtype.ext ?_
      change (⁅a, ⁅b, c⁆⁆.deriv : Module.End R T) =
        (⁅⁅a, b⁆, c⁆.deriv : Module.End R T) + (⁅b, ⁅a, c⁆⁆.deriv : Module.End R T)
      simp only [lie_deriv, lie_vec, add_lie, lie_add, map_sub, _root_.LinearMap.sub_apply,
        leibniz_lie a.deriv.1 b.deriv.1 c.deriv.1]
      have d1 := mem_ltsDerivSubalgebra_bracket_ltsLeftMul a.deriv.2 b.vec c.vec
      have d2 := mem_ltsDerivSubalgebra_bracket_ltsLeftMul b.deriv.2 a.vec c.vec
      have d3 := mem_ltsDerivSubalgebra_bracket_ltsLeftMul c.deriv.2 a.vec b.vec
      have hskew : ∀ u v : T, ltsLeftMul tri u v = -ltsLeftMul tri v u := fun u v ↦ by
        ext w; exact hT.swap_left v u w
      have h3 : ⁅ltsLeftMul tri a.vec b.vec, c.deriv.1⁆ =
          -ltsLeftMul tri (c.deriv.1 a.vec) b.vec - ltsLeftMul tri a.vec (c.deriv.1 b.vec) := by
        rw [← lie_skew, d3]; abel
      rw [d1, d2, h3, hskew b.vec (a.deriv.1 c.vec), hskew b.vec (c.deriv.1 a.vec)]
      abel

/-- `LieAlgebra R` instance on `LTSDerivEnvelopingLie`. -/
instance instLieAlgebra : LieAlgebra R (LTSDerivEnvelopingLie tri hT) where
  lie_smul r a b := by
    ext : 1
    · simp [smul_sub]
    · refine Subtype.ext ?_
      change ⁅a.deriv.1, r • b.deriv.1⁆ + ltsLeftMul tri a.vec (r • b.vec) =
        r • (⁅a.deriv.1, b.deriv.1⁆ + ltsLeftMul tri a.vec b.vec)
      simp only [lie_smul, map_smul, smul_add]

end LTSDerivEnvelopingLie

/-- The standard enveloping Lie algebra `T ⊕ L(T, T)` of a Lie triple system `tri`. -/
@[ext] structure LTSEnvelopingLie (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) where
  /-- Vector part in `T`. -/
  vec : T
  /-- Inner derivation part in `ltsInnerSubalgebra tri hT`. -/
  inner : ltsInnerSubalgebra tri hT

namespace LTSEnvelopingLie

variable {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {hT : IsLieTripleSystem tri}

instance : Zero (LTSEnvelopingLie tri hT) := ⟨⟨0, 0⟩⟩

instance : Inhabited (LTSEnvelopingLie tri hT) := ⟨0⟩

instance : Add (LTSEnvelopingLie tri hT) := ⟨fun a b ↦ ⟨a.vec + b.vec, a.inner + b.inner⟩⟩

instance : Neg (LTSEnvelopingLie tri hT) := ⟨fun a ↦ ⟨-a.vec, -a.inner⟩⟩

instance : Sub (LTSEnvelopingLie tri hT) := ⟨fun a b ↦ ⟨a.vec - b.vec, a.inner - b.inner⟩⟩

instance : SMul ℕ (LTSEnvelopingLie tri hT) := ⟨fun n a ↦ ⟨n • a.vec, n • a.inner⟩⟩

instance : SMul ℤ (LTSEnvelopingLie tri hT) := ⟨fun n a ↦ ⟨n • a.vec, n • a.inner⟩⟩

instance : SMul R (LTSEnvelopingLie tri hT) := ⟨fun r a ↦ ⟨r • a.vec, r • a.inner⟩⟩

instance instAddCommGroup : AddCommGroup (LTSEnvelopingLie tri hT) :=
  Function.Injective.addCommGroup
    (fun a : LTSEnvelopingLie tri hT ↦ (a.vec, a.inner))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (LTSEnvelopingLie tri hT) :=
  Function.Injective.module R
    ⟨⟨fun a : LTSEnvelopingLie tri hT ↦ (a.vec, a.inner), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)

/-- Lie bracket `[(x₁, D₁), (x₂, D₂)] = (D₁ x₂ - D₂ x₁, [D₁, D₂] + L(x₁, x₂))`. -/
instance instBracket : Bracket (LTSEnvelopingLie tri hT) (LTSEnvelopingLie tri hT) where
  bracket a b :=
    ⟨a.inner.1 b.vec - b.inner.1 a.vec,
     ⁅a.inner, b.inner⁆ +
       ⟨ltsLeftMul tri a.vec b.vec, ltsLeftMul_mem_ltsInnerSubalgebra tri hT _ _⟩⟩

@[simp, grind =] theorem zero_vec : (0 : LTSEnvelopingLie tri hT).vec = 0 := rfl

@[simp, grind =] theorem zero_inner : (0 : LTSEnvelopingLie tri hT).inner = 0 := rfl

@[simp, grind =] theorem add_vec (a b : LTSEnvelopingLie tri hT) :
    (a + b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem add_inner (a b : LTSEnvelopingLie tri hT) :
    (a + b).inner = a.inner + b.inner := rfl

@[simp, grind =] theorem neg_vec (a : LTSEnvelopingLie tri hT) : (-a).vec = -a.vec := rfl

@[simp, grind =] theorem neg_inner (a : LTSEnvelopingLie tri hT) :
    (-a).inner = -a.inner := rfl

@[simp, grind =] theorem sub_vec (a b : LTSEnvelopingLie tri hT) :
    (a - b).vec = a.vec - b.vec := rfl

@[simp, grind =] theorem sub_inner (a b : LTSEnvelopingLie tri hT) :
    (a - b).inner = a.inner - b.inner := rfl

@[simp, grind =] theorem smul_vec (r : R) (a : LTSEnvelopingLie tri hT) :
    (r • a).vec = r • a.vec := rfl

@[simp, grind =] theorem smul_inner (r : R) (a : LTSEnvelopingLie tri hT) :
    (r • a).inner = r • a.inner := rfl

@[simp, grind =] theorem lie_vec (a b : LTSEnvelopingLie tri hT) :
    ⁅a, b⁆.vec = a.inner.1 b.vec - b.inner.1 a.vec := rfl

@[simp, grind =] theorem lie_inner (a b : LTSEnvelopingLie tri hT) :
    (⁅a, b⁆.inner : Module.End R T) = ⁅a.inner.1, b.inner.1⁆ + ltsLeftMul tri a.vec b.vec := rfl

/-- `LieRing` instance on `LTSEnvelopingLie`, transferred from `LTSDerivEnvelopingLie`. -/
instance instLieRing : LieRing (LTSEnvelopingLie tri hT) where
  add_lie a b c := by
    let f : LTSEnvelopingLie tri hT → LTSDerivEnvelopingLie tri hT := fun x ↦
      ⟨x.vec, ⟨x.inner.1, ltsInnerSubalgebra_le_ltsDerivSubalgebra tri hT x.inner.2⟩⟩
    have finj : Function.Injective f := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by
      cases h; rfl
    have flie : ∀ u v : LTSEnvelopingLie tri hT, f ⁅u, v⁆ = ⁅f u, f v⁆ := fun _ _ ↦ rfl
    exact finj (by rw [flie]; exact add_lie (f a) (f b) (f c))
  lie_add a b c := by
    let f : LTSEnvelopingLie tri hT → LTSDerivEnvelopingLie tri hT := fun x ↦
      ⟨x.vec, ⟨x.inner.1, ltsInnerSubalgebra_le_ltsDerivSubalgebra tri hT x.inner.2⟩⟩
    have finj : Function.Injective f := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by
      cases h; rfl
    have flie : ∀ u v : LTSEnvelopingLie tri hT, f ⁅u, v⁆ = ⁅f u, f v⁆ := fun _ _ ↦ rfl
    exact finj (by rw [flie]; exact lie_add (f a) (f b) (f c))
  lie_self a := by
    let f : LTSEnvelopingLie tri hT → LTSDerivEnvelopingLie tri hT := fun x ↦
      ⟨x.vec, ⟨x.inner.1, ltsInnerSubalgebra_le_ltsDerivSubalgebra tri hT x.inner.2⟩⟩
    have finj : Function.Injective f := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by
      cases h; rfl
    have flie : ∀ u v : LTSEnvelopingLie tri hT, f ⁅u, v⁆ = ⁅f u, f v⁆ := fun _ _ ↦ rfl
    exact finj (by rw [flie, lie_self]; rfl)
  leibniz_lie a b c := by
    let f : LTSEnvelopingLie tri hT → LTSDerivEnvelopingLie tri hT := fun x ↦
      ⟨x.vec, ⟨x.inner.1, ltsInnerSubalgebra_le_ltsDerivSubalgebra tri hT x.inner.2⟩⟩
    have finj : Function.Injective f := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by
      cases h; rfl
    have flie : ∀ u v : LTSEnvelopingLie tri hT, f ⁅u, v⁆ = ⁅f u, f v⁆ := fun _ _ ↦ rfl
    have fadd : ∀ u v : LTSEnvelopingLie tri hT, f (u + v) = f u + f v := fun _ _ ↦ rfl
    exact finj (by simp only [flie, fadd]; exact leibniz_lie (f a) (f b) (f c))

/-- `LieAlgebra R` instance on `LTSEnvelopingLie`. -/
instance instLieAlgebra : LieAlgebra R (LTSEnvelopingLie tri hT) where
  lie_smul r a b := by
    ext : 1
    · simp [smul_sub]
    · refine Subtype.ext ?_
      change ⁅a.inner.1, r • b.inner.1⁆ + ltsLeftMul tri a.vec (r • b.vec) =
        r • (⁅a.inner.1, b.inner.1⁆ + ltsLeftMul tri a.vec b.vec)
      simp only [lie_smul, map_smul, smul_add]

/-- Canonical Lie algebra embedding `LTSEnvelopingLie →ₗ⁅R⁆ LTSDerivEnvelopingLie`. -/
@[expose] def toLTSDerivEnvelopingLie :
    LTSEnvelopingLie tri hT →ₗ⁅R⁆ LTSDerivEnvelopingLie tri hT where
  toFun a := ⟨a.vec, ⟨a.inner.1, ltsInnerSubalgebra_le_ltsDerivSubalgebra tri hT a.inner.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp, grind =] theorem toLTSDerivEnvelopingLie_vec (a : LTSEnvelopingLie tri hT) :
    (toLTSDerivEnvelopingLie a).vec = a.vec := rfl

@[simp, grind =] theorem toLTSDerivEnvelopingLie_deriv (a : LTSEnvelopingLie tri hT) :
    ((toLTSDerivEnvelopingLie a).deriv : Module.End R T) = a.inner.1 := rfl

end LTSEnvelopingLie

/-! ### Part 2: Canonical Invariant Bilinear Form on `LTSEnvelopingLie` -/

section LTSEnvelopeForm

variable {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {hT : IsLieTripleSystem tri}

/-- Tensor-level bilinear pairing `(u₁ ⊗ v₁, u₂ ⊗ v₂) ↦ b (tri u₁ v₁ u₂) v₂` on `T ⊗[R] T`. -/
@[expose] def ltsTensorForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) :
    BilinForm R (T ⊗[R] T) where
  toFun t₁ := TensorProduct.lift (b.compLeft (ltsTensorMap tri t₁))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp

@[simp, grind =] theorem ltsTensorForm_tmul (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) (u₁ v₁ u₂ v₂ : T) :
    ltsTensorForm tri b (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) = b (tri u₁ v₁ u₂) v₂ := rfl

/-- Symmetry of `PaperLib.LinearMap.ltsTensorForm` whenever `b` is right-invariant. -/
theorem isSymm_ltsTensorForm {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {b : BilinForm R T}
    (hbr : IsRightInvariant b tri) : (ltsTensorForm tri b).IsSymm := ⟨fun t₁ t₂ ↦ by
  induction t₁ using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul u₂ v₂ => exact hbr u₁ v₁ u₂ v₂
    | add x y hx hy => simp only [map_add, _root_.LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, _root_.LinearMap.add_apply, hx, hy]⟩

/-- The kernel `_root_.LinearMap.ker (ltsTensorMap tri)` is orthogonal on both sides to `T ⊗[R] T`
under `ltsTensorForm tri b` whenever `b` is right-invariant. -/
theorem ker_ltsTensorMap_orthogonal_ltsTensorForm (b : BilinForm R T)
    (hbr : IsRightInvariant b tri) {t₁ t₂ : T ⊗[R] T}
    (ht : t₁ ∈ _root_.LinearMap.ker (ltsTensorMap tri) ∨
      t₂ ∈ _root_.LinearMap.ker (ltsTensorMap tri)) :
    ltsTensorForm tri b t₁ t₂ = 0 := by
  rcases ht with h1 | h2
  · rw [_root_.LinearMap.mem_ker] at h1
    change TensorProduct.lift (b.compLeft (ltsTensorMap tri t₁)) t₂ = 0
    rw [h1]
    induction t₂ using TensorProduct.inductionOn with
    | tmul u v => simp
    | add x y hx hy => simp [map_add, hx, hy]
  · rw [_root_.LinearMap.mem_ker] at h2
    rw [(isSymm_ltsTensorForm hbr).eq t₁ t₂]
    change TensorProduct.lift (b.compLeft (ltsTensorMap tri t₂)) t₁ = 0
    rw [h2]
    induction t₁ using TensorProduct.inductionOn with
    | tmul u v => simp
    | add x y hx hy => simp [map_add, hx, hy]

/-- Canonical symmetric bilinear form on `ltsInnerSubalgebra tri hT` induced by a right-invariant
form `b` on `T`, via `TensorProduct.lift` and `LinearMap.quotKerEquivRange`. -/
noncomputable def ltsInnerForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) :
    BilinForm R (ltsInnerSubalgebra tri hT) where
  toFun D₁ :=
    (((_root_.LinearMap.ker (ltsTensorMap tri)).liftQ (TensorProduct.lift (b.compLeft D₁.1)) (by
      intro t₂ ht₂; obtain ⟨t₁, ht₁⟩ := D₁.2
      rw [_root_.LinearMap.mem_ker]
      have hl : TensorProduct.lift (b.compLeft D₁.1) t₂ = ltsTensorForm tri b t₁ t₂ := by
        rw [← ht₁]; rfl
      rw [hl]
      exact ker_ltsTensorMap_orthogonal_ltsTensorForm b hbr (Or.inr ht₂))).comp
      (_root_.LinearMap.quotKerEquivRange (ltsTensorMap tri)).symm.toLinearMap).comp
      ({ toFun := fun D ↦ ⟨D.1, D.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        ltsInnerSubalgebra tri hT →ₗ[R] _root_.LinearMap.range (ltsTensorMap tri))
  map_add' D₁ D₂ := by
    refine _root_.LinearMap.ext fun D₃ ↦ ?_
    obtain ⟨t₃, ht₃⟩ := D₃.2
    have hq : (_root_.LinearMap.quotKerEquivRange (ltsTensorMap tri)).symm ⟨D₃.1, D₃.2⟩ =
        (_root_.LinearMap.ker (ltsTensorMap tri)).mkQ t₃ := by
      apply (_root_.LinearMap.quotKerEquivRange (ltsTensorMap tri)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (by simp [_root_.LinearMap.quotKerEquivRange_apply_mk, ht₃])
    have hlin : TensorProduct.lift (b.compLeft (D₁.1 + D₂.1)) =
        TensorProduct.lift (b.compLeft D₁.1) + TensorProduct.lift (b.compLeft D₂.1) :=
      TensorProduct.ext' fun _ _ ↦ by simp
    simp only [_root_.LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.LinearMap.coe_mk,
      AddHom.coe_mk, hq, Submodule.mkQ_apply, Submodule.liftQ_apply, _root_.LinearMap.add_apply]
    change TensorProduct.lift (b.compLeft (D₁.1 + D₂.1)) t₃ =
      TensorProduct.lift (b.compLeft D₁.1) t₃ + TensorProduct.lift (b.compLeft D₂.1) t₃
    rw [hlin, _root_.LinearMap.add_apply]
  map_smul' r D₁ := by
    refine _root_.LinearMap.ext fun D₃ ↦ ?_
    obtain ⟨t₃, ht₃⟩ := D₃.2
    have hq : (_root_.LinearMap.quotKerEquivRange (ltsTensorMap tri)).symm ⟨D₃.1, D₃.2⟩ =
        (_root_.LinearMap.ker (ltsTensorMap tri)).mkQ t₃ := by
      apply (_root_.LinearMap.quotKerEquivRange (ltsTensorMap tri)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (by simp [_root_.LinearMap.quotKerEquivRange_apply_mk, ht₃])
    have hlin : TensorProduct.lift (b.compLeft (r • D₁.1)) =
        r • TensorProduct.lift (b.compLeft D₁.1) :=
      TensorProduct.ext' fun _ _ ↦ by simp
    simp only [_root_.LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.LinearMap.coe_mk,
      AddHom.coe_mk, hq, Submodule.mkQ_apply, Submodule.liftQ_apply, _root_.LinearMap.smul_apply,
      RingHom.id_apply]
    change TensorProduct.lift (b.compLeft (r • D₁.1)) t₃ =
      r • TensorProduct.lift (b.compLeft D₁.1) t₃
    rw [hlin, _root_.LinearMap.smul_apply]

@[simp] theorem ltsInnerForm_apply_ltsLeftMul_right (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbr : IsRightInvariant b tri)
    (D₁ : ltsInnerSubalgebra tri hT) (u₂ v₂ : T) :
    ltsInnerForm tri hT b hbr D₁
        ⟨ltsLeftMul tri u₂ v₂, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₂ v₂⟩ =
      b (D₁.1 u₂) v₂ := by
  have hk := _root_.LinearMap.quotKerEquivRange_symm_apply_image (ltsTensorMap tri) (u₂ ⊗ₜ[R] v₂)
    ⟨u₂ ⊗ₜ[R] v₂, rfl⟩
  have hsub : (⟨ltsLeftMul tri u₂ v₂,
      (⟨ltsLeftMul tri u₂ v₂, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₂ v₂⟩ :
        ltsInnerSubalgebra tri hT).2⟩ : _root_.LinearMap.range (ltsTensorMap tri)) =
      ⟨ltsTensorMap tri (u₂ ⊗ₜ[R] v₂), ⟨u₂ ⊗ₜ[R] v₂, rfl⟩⟩ := Subtype.ext rfl
  simp only [ltsInnerForm, _root_.LinearMap.coe_mk, AddHom.coe_mk, _root_.LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [hsub, hk]
  simp

theorem ltsInnerForm_apply_ltsLeftMul (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbr : IsRightInvariant b tri)
    (u₁ v₁ u₂ v₂ : T) :
    ltsInnerForm tri hT b hbr
        ⟨ltsLeftMul tri u₁ v₁, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₁ v₁⟩
        ⟨ltsLeftMul tri u₂ v₂, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₂ v₂⟩ =
      b (tri u₁ v₁ u₂) v₂ := by
  rw [ltsInnerForm_apply_ltsLeftMul_right]; rfl

/-- Symmetry of `PaperLib.LinearMap.ltsInnerForm`. -/
theorem isSymm_ltsInnerForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) :
    (ltsInnerForm tri hT b hbr).IsSymm := ⟨fun D₁ D₂ ↦ by
  let f : T ⊗[R] T →ₗ[R] ltsInnerSubalgebra tri hT :=
    { toFun := fun t ↦ ⟨ltsTensorMap tri t, ⟨t, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  rcases D₁ with ⟨_, t₁, rfl⟩; rcases D₂ with ⟨_, t₂, rfl⟩
  change ltsInnerForm tri hT b hbr (f t₁) (f t₂) = ltsInnerForm tri hT b hbr (f t₂) (f t₁)
  induction t₁ using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [f, _root_.LinearMap.coe_mk, AddHom.coe_mk, ltsTensorMap_tmul,
        ltsInnerForm_apply_ltsLeftMul]
      exact hbr u₁ v₁ u₂ v₂
    | add x y hx hy => simp only [map_add, _root_.LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, _root_.LinearMap.add_apply, hx, hy]⟩

/-- Nondegeneracy of `PaperLib.LinearMap.ltsInnerForm` when `b` is nondegenerate. -/
theorem nondegenerate_ltsInnerForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (hbn : b.Nondegenerate) :
    (ltsInnerForm tri hT b hbr).Nondegenerate := by
  have hsym := isSymm_ltsInnerForm tri hT b hbr
  refine ⟨fun D₁ hD₁ ↦ ?_, fun D₂ hD₂ ↦ ?_⟩
  · ext u₂; refine hbn.1 (D₁.1 u₂) fun v₂ ↦ ?_
    simpa only [ltsInnerForm_apply_ltsLeftMul_right] using
      hD₁ ⟨ltsLeftMul tri u₂ v₂, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₂ v₂⟩
  · ext u₂; refine hbn.1 (D₂.1 u₂) fun v₂ ↦ ?_
    have h0 := hD₂ ⟨ltsLeftMul tri u₂ v₂, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u₂ v₂⟩
    rw [hsym.eq] at h0; simpa only [ltsInnerForm_apply_ltsLeftMul_right] using h0

/-- Canonical invariant symmetric bilinear form on `LTSEnvelopingLie tri hT`:
`((x₁, D₁), (x₂, D₂)) ↦ b x₁ x₂ + ltsInnerForm tri hT b hbr D₁ D₂`. -/
@[expose] noncomputable def ltsEnvelopeForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbr : IsRightInvariant b tri) :
    BilinForm R (LTSEnvelopingLie tri hT) :=
  let fV : LTSEnvelopingLie tri hT →ₗ[R] T :=
    { toFun := LTSEnvelopingLie.vec, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fI : LTSEnvelopingLie tri hT →ₗ[R] ltsInnerSubalgebra tri hT :=
    { toFun := LTSEnvelopingLie.inner, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  b.compl₁₂ fV fV + (ltsInnerForm tri hT b hbr).compl₁₂ fI fI

theorem ltsEnvelopeForm_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (g₁ g₂ : LTSEnvelopingLie tri hT) :
    ltsEnvelopeForm tri hT b hbr g₁ g₂ =
      b g₁.vec g₂.vec + ltsInnerForm tri hT b hbr g₁.inner g₂.inner := rfl

@[simp, grind =] theorem ltsEnvelopeForm_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbr : IsRightInvariant b tri)
    (g₁ g₂ : LTSEnvelopingLie tri hT) :
    ltsEnvelopeForm tri hT b hbr g₁ g₂ =
      b g₁.vec g₂.vec + ltsInnerForm tri hT b hbr g₁.inner g₂.inner := rfl

theorem ltsEnvelopeForm_vec (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (x y : T) :
    ltsEnvelopeForm tri hT b hbr ⟨x, 0⟩ ⟨y, 0⟩ = b x y := by simp

theorem ltsEnvelopeForm_vec_inner (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (x : T) (D : ltsInnerSubalgebra tri hT) :
    ltsEnvelopeForm tri hT b hbr ⟨x, 0⟩ ⟨0, D⟩ = 0 := by simp

theorem ltsEnvelopeForm_inner_vec (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (D : ltsInnerSubalgebra tri hT) (x : T) :
    ltsEnvelopeForm tri hT b hbr ⟨0, D⟩ ⟨x, 0⟩ = 0 := by simp

/-- Uniqueness of `PaperLib.LinearMap.ltsEnvelopeForm` among bilinear forms on
`LTSEnvelopingLie tri hT` extending `b` orthogonally and matching `b (tri u v x) y` on inner
generators. -/
theorem eq_ltsEnvelopeForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbr : IsRightInvariant b tri) (B : BilinForm R (LTSEnvelopingLie tri hT))
    (hvv : ∀ x y : T, B ⟨x, 0⟩ ⟨y, 0⟩ = b x y)
    (hvi : ∀ (x : T) (D : ltsInnerSubalgebra tri hT), B ⟨x, 0⟩ ⟨0, D⟩ = 0)
    (hiv : ∀ (D : ltsInnerSubalgebra tri hT) (x : T), B ⟨0, D⟩ ⟨x, 0⟩ = 0)
    (hii : ∀ u v x y : T,
      B ⟨0, ⟨ltsLeftMul tri u v, ltsLeftMul_mem_ltsInnerSubalgebra tri hT u v⟩⟩
        ⟨0, ⟨ltsLeftMul tri x y, ltsLeftMul_mem_ltsInnerSubalgebra tri hT x y⟩⟩ = b (tri u v x) y) :
    B = ltsEnvelopeForm tri hT b hbr := by
  ext g₁ g₂
  have hg1 : g₁ = ⟨g₁.vec, 0⟩ + ⟨0, g₁.inner⟩ := by ext <;> simp
  have hg2 : g₂ = ⟨g₂.vec, 0⟩ + ⟨0, g₂.inner⟩ := by ext <;> simp
  conv_lhs => rw [hg1, hg2]
  simp only [map_add, _root_.LinearMap.add_apply, hvv, hvi, hiv, add_zero, zero_add,
    ltsEnvelopeForm_apply]
  congr 1
  let f : T ⊗[R] T →ₗ[R] ltsInnerSubalgebra tri hT :=
    { toFun := fun t ↦ ⟨ltsTensorMap tri t, ⟨t, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  rcases g₁.inner with ⟨_, t₁, rfl⟩
  rcases g₂.inner with ⟨_, t₂, rfl⟩
  change B ⟨0, f t₁⟩ ⟨0, f t₂⟩ = ltsInnerForm tri hT b hbr (f t₁) (f t₂)
  induction t₁ using TensorProduct.inductionOn with
  | tmul u v =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul x y => simpa [f] using hii u v x y
    | add x y hx hy =>
      have hz : (⟨0, f (x + y)⟩ : LTSEnvelopingLie tri hT) = ⟨0, f x⟩ + ⟨0, f y⟩ := by
        ext : 1 <;> simp [map_add]
      rw [hz, map_add, hx, hy, map_add, map_add]
  | add x y hx hy =>
    have hz : (⟨0, f (x + y)⟩ : LTSEnvelopingLie tri hT) = ⟨0, f x⟩ + ⟨0, f y⟩ := by
      ext : 1 <;> simp [map_add]
    rw [hz, map_add, _root_.LinearMap.add_apply, hx, hy, map_add, map_add,
      _root_.LinearMap.add_apply]

/-- Symmetry of `PaperLib.LinearMap.ltsEnvelopeForm`. -/
theorem isSymm_ltsEnvelopeForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (hbs : b.IsSymm) (hbr : IsRightInvariant b tri) :
    (ltsEnvelopeForm tri hT b hbr).IsSymm := ⟨fun g₁ g₂ ↦ by
  simp only [ltsEnvelopeForm_apply, hbs.eq g₁.vec g₂.vec,
    (isSymm_ltsInnerForm tri hT b hbr).eq g₁.inner g₂.inner]⟩

/-- Lie invariance of `PaperLib.LinearMap.ltsEnvelopeForm` on `LTSEnvelopingLie tri hT`. -/
theorem lieInvariant_ltsEnvelopeForm (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbs : b.IsSymm)
    (hbr : IsRightInvariant b tri) :
    (ltsEnvelopeForm tri hT b hbr).lieInvariant (LTSEnvelopingLie tri hT) := by
  have hbl := hbr.isLeftInvariant hbs hT.swap_left
  have hsym := isSymm_ltsInnerForm tri hT b hbr
  have hD_vec : ∀ (D : ltsInnerSubalgebra tri hT) (x y : T), b (D.1 x) y + b x (D.1 y) = 0 := by
    rintro ⟨_, t, rfl⟩ x y
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [ltsTensorMap_tmul, ltsLeftMul_apply]
      rw [hbl u v x y, neg_add_cancel]
    | add a c ha hc =>
      simp only [map_add, _root_.LinearMap.add_apply] at ha hc ⊢
      rw [add_add_add_comm, ha, hc, add_zero]
  have hD_inn : ∀ D₁ D₂ D₃ : ltsInnerSubalgebra tri hT,
      ltsInnerForm tri hT b hbr ⁅D₁, D₂⁆ D₃ + ltsInnerForm tri hT b hbr D₂ ⁅D₁, D₃⁆ = 0 := by
    let f : T ⊗[R] T →ₗ[R] ltsInnerSubalgebra tri hT :=
      { toFun := fun t ↦ ⟨ltsTensorMap tri t, ⟨t, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    rintro ⟨_, t₁, rfl⟩ ⟨_, t₂, rfl⟩ ⟨_, t₃, rfl⟩
    change ltsInnerForm tri hT b hbr ⁅f t₁, f t₂⁆ (f t₃) +
      ltsInnerForm tri hT b hbr (f t₂) ⁅f t₁, f t₃⁆ = 0
    induction t₁ using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        induction t₃ using TensorProduct.inductionOn with
        | tmul a₃ b₃ =>
          have hbr_inn : ∀ u₁ v₁ u₂ v₂ : T,
              ⁅f (u₁ ⊗ₜ[R] v₁), f (u₂ ⊗ₜ[R] v₂)⁆ =
                f (tri u₁ v₁ u₂ ⊗ₜ[R] v₂) + f (u₂ ⊗ₜ[R] tri u₁ v₁ v₂) := fun u₁ v₁ u₂ v₂ ↦
            Subtype.ext (mem_ltsDerivSubalgebra_bracket_ltsLeftMul (hT.2.2 u₁ v₁) u₂ v₂)
          rw [hbr_inn a₁ b₁ a₂ b₂, hbr_inn a₁ b₁ a₃ b₃, map_add, _root_.LinearMap.add_apply,
            map_add]
          simp only [f, _root_.LinearMap.coe_mk, AddHom.coe_mk, ltsTensorMap_tmul,
            ltsInnerForm_apply_ltsLeftMul]
          have hd := congrArg (fun t ↦ b t b₃) (hT.2.2 a₁ b₁ a₂ b₂ a₃)
          simp only [map_add, _root_.LinearMap.add_apply] at hd
          have hl := hbl a₁ b₁ (tri a₂ b₂ a₃) b₃
          calc (b (tri (tri a₁ b₁ a₂) b₂ a₃) b₃ + b (tri a₂ (tri a₁ b₁ b₂) a₃) b₃) +
                  (b (tri a₂ b₂ (tri a₁ b₁ a₃)) b₃ + b (tri a₂ b₂ a₃) (tri a₁ b₁ b₃))
              = (b (tri (tri a₁ b₁ a₂) b₂ a₃) b₃ + b (tri a₂ (tri a₁ b₁ b₂) a₃) b₃ +
                  b (tri a₂ b₂ (tri a₁ b₁ a₃)) b₃) + b (tri a₂ b₂ a₃) (tri a₁ b₁ b₃) := by abel
            _ = b (tri a₁ b₁ (tri a₂ b₂ a₃)) b₃ + b (tri a₂ b₂ a₃) (tri a₁ b₁ b₃) := by rw [hd]
            _ = 0 := by rw [hl, neg_add_cancel]
        | add p q hp hq =>
          simp only [map_add, lie_add]
          rw [add_add_add_comm, hp, hq, add_zero]
      | add p q hp hq =>
        simp only [map_add, lie_add, _root_.LinearMap.add_apply]
        rw [add_add_add_comm, hp, hq, add_zero]
    | add p q hp hq =>
      simp only [map_add, add_lie, _root_.LinearMap.add_apply]
      rw [add_add_add_comm, hp, hq, add_zero]
  intro g₁ g₂ g₃; refine eq_neg_of_add_eq_zero_left ?_
  simp only [ltsEnvelopeForm_apply, LTSEnvelopingLie.lie_vec, map_sub, _root_.LinearMap.sub_apply]
  have h12 : ⁅g₁, g₂⁆.inner =
      ⁅g₁.inner, g₂.inner⁆ +
        ⟨ltsLeftMul tri g₁.vec g₂.vec, ltsLeftMul_mem_ltsInnerSubalgebra tri hT _ _⟩ :=
    Subtype.ext rfl
  have h13 : ⁅g₁, g₃⁆.inner =
      ⁅g₁.inner, g₃.inner⁆ +
        ⟨ltsLeftMul tri g₁.vec g₃.vec, ltsLeftMul_mem_ltsInnerSubalgebra tri hT _ _⟩ :=
    Subtype.ext rfl
  have hv := hD_vec g₁.inner g₂.vec g₃.vec
  have hi := hD_inn g₁.inner g₂.inner g₃.inner
  rw [h12, h13, map_add, _root_.LinearMap.add_apply, map_add,
    show ltsInnerForm tri hT b hbr
        ⟨ltsLeftMul tri g₁.vec g₂.vec, ltsLeftMul_mem_ltsInnerSubalgebra tri hT _ _⟩ g₃.inner =
      b g₂.vec (g₃.inner.1 g₁.vec) by rw [hsym.eq, ltsInnerForm_apply_ltsLeftMul_right, hbs.eq],
    ltsInnerForm_apply_ltsLeftMul_right, eq_neg_of_add_eq_zero_left hv,
    eq_neg_of_add_eq_zero_left hi]
  abel

/-- Nondegeneracy equivalence for `PaperLib.LinearMap.ltsEnvelopeForm`: it is nondegenerate on
`LTSEnvelopingLie tri hT` if and only if `b` is nondegenerate on `T`. -/
theorem nondegenerate_ltsEnvelopeForm_iff (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (hbr : IsRightInvariant b tri) :
    (ltsEnvelopeForm tri hT b hbr).Nondegenerate ↔ b.Nondegenerate := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun h ↦ ⟨fun g₁ hg₁ ↦ ?_, fun g₂ hg₂ ↦ ?_⟩⟩
  · exact congrArg LTSEnvelopingLie.vec (h.1 ⟨x, 0⟩ fun g₂ ↦ by simp [hx g₂.vec])
  · exact congrArg LTSEnvelopingLie.vec (h.2 ⟨y, 0⟩ fun g₁ ↦ by simp [hy g₁.vec])
  · have hi := nondegenerate_ltsInnerForm tri hT b hbr h
    ext : 1
    · rw [LTSEnvelopingLie.zero_vec]; exact h.1 g₁.vec fun y ↦ by simpa using hg₁ ⟨y, 0⟩
    · rw [LTSEnvelopingLie.zero_inner]
      exact hi.1 g₁.inner fun D₂ ↦ by simpa using hg₁ ⟨0, D₂⟩
  · have hi := nondegenerate_ltsInnerForm tri hT b hbr h
    ext : 1
    · rw [LTSEnvelopingLie.zero_vec]; exact h.2 g₂.vec fun x ↦ by simpa using hg₂ ⟨x, 0⟩
    · rw [LTSEnvelopingLie.zero_inner]
      exact hi.2 g₂.inner fun D₁ ↦ by simpa using hg₂ ⟨0, D₁⟩

end LTSEnvelopeForm

end LTSEnvelope

/-! ### Part 3: Endomorphism Symmetry, Phi Forms, and Exact Sequences for LTS Derivations -/

section PhiFormAndLTSExact

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- An endomorphism `f : End_R(T)` is *`b`-symmetric* if `b (f x) y = b x (f y)` for all `x, y`. -/
@[expose] def IsEndSymm (b : BilinForm R T) (f : Module.End R T) : Prop :=
  ∀ x y : T, b (f x) y = b x (f y)

theorem isEndSymm_def (b : BilinForm R T) (f : Module.End R T) :
    IsEndSymm b f ↔ ∀ x y : T, b (f x) y = b x (f y) := Iff.rfl

@[grind =] theorem isEndSymm_iff (b : BilinForm R T) (f : Module.End R T) :
    IsEndSymm b f ↔ ∀ x y : T, b (f x) y = b x (f y) := Iff.rfl

/-- An endomorphism `f : End_R(T)` is *`b`-skew* if `b (f x) y + b x (f y) = 0` for all `x, y`. -/
@[expose] def IsEndSkew (b : BilinForm R T) (f : Module.End R T) : Prop :=
  ∀ x y : T, b (f x) y + b x (f y) = 0

theorem isEndSkew_def (b : BilinForm R T) (f : Module.End R T) :
    IsEndSkew b f ↔ ∀ x y : T, b (f x) y + b x (f y) = 0 := Iff.rfl

@[grind =] theorem isEndSkew_iff (b : BilinForm R T) (f : Module.End R T) :
    IsEndSkew b f ↔ ∀ x y : T, b (f x) y + b x (f y) = 0 := Iff.rfl

/-- The `R`-linear map `End_R(T) →ₗ[R] BilinForm R T` sending `f` to
`Φ_f(x, y) = b (f x) y + b x (f y)`. -/
@[expose] def phiBilinForm (b : BilinForm R T) : Module.End R T →ₗ[R] BilinForm R T where
  toFun f := b.compLeft f + b.compRight f
  map_add' f g := by ext x y; simp; abel
  map_smul' r f := by ext x y; simp [smul_add]

theorem phiBilinForm_def (b : BilinForm R T) (f : Module.End R T) :
    phiBilinForm b f = b.compLeft f + b.compRight f := rfl

@[simp, grind =] theorem phiBilinForm_apply (b : BilinForm R T) (f : Module.End R T) (x y : T) :
    phiBilinForm b f x y = b (f x) y + b x (f y) := rfl

theorem phiBilinForm_eq_zero_iff (b : BilinForm R T) (f : Module.End R T) :
    phiBilinForm b f = 0 ↔ IsEndSkew b f := by
  simp only [_root_.LinearMap.ext_iff, phiBilinForm_apply, _root_.LinearMap.zero_apply,
    isEndSkew_iff]

/-- Symmetry of `phiBilinForm b f` whenever `b` is symmetric. -/
theorem phiBilinForm_isSymm {b : BilinForm R T} (hbs : b.IsSymm) (f : Module.End R T) :
    (phiBilinForm b f).IsSymm := ⟨fun x y ↦ by
  simp only [phiBilinForm_apply, hbs.eq (f x) y, hbs.eq x (f y), add_comm]⟩

/-- Left-invariance of `phiBilinForm b f` when `b` is left-invariant and `f` is a derivation of
`tri`. -/
theorem phiBilinForm_isLeftInvariant_of_ltsDeriv {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {b : BilinForm R T} (hbl : IsLeftInvariant b tri) {f : Module.End R T}
    (hf : ∀ x y z : T, f (tri x y z) = tri (f x) y z + tri x (f y) z + tri x y (f z)) :
    IsLeftInvariant (phiBilinForm b f) tri := fun x y z u ↦ by
  simp only [phiBilinForm_apply, hf, map_add, _root_.LinearMap.add_apply]
  rw [hbl (f x) y z u, hbl x (f y) z u, hbl x y (f z) u, hbl x y z (f u)]; abel

/-- Right-invariance of `phiBilinForm b f` when `b` is right-invariant and `f` is a derivation of
`tri`. -/
theorem phiBilinForm_isRightInvariant_of_ltsDeriv {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {b : BilinForm R T} (hbr : IsRightInvariant b tri) {f : Module.End R T}
    (hf : ∀ x y z : T, f (tri x y z) = tri (f x) y z + tri x (f y) z + tri x y (f z)) :
    IsRightInvariant (phiBilinForm b f) tri := fun x y z u ↦ by
  simp only [phiBilinForm_apply, hf, map_add, _root_.LinearMap.add_apply]
  rw [hbr (f x) y z u, hbr x (f y) z u, hbr x y (f z) u, hbr x y z (f u)]; abel

/-- The linear map `ltsDerivSubalgebra tri hT →ₗ[R] BilinForm R T` sending `D ↦ phiBilinForm b D`.
-/
@[expose] def phiLtsDerivMap (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) : ltsDerivSubalgebra tri hT →ₗ[R] BilinForm R T :=
  (phiBilinForm b).comp (ltsDerivSubalgebra tri hT).subtype

theorem phiLtsDerivMap_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) (D : ltsDerivSubalgebra tri hT) :
    phiLtsDerivMap tri hT b D = phiBilinForm b D.1 := rfl

@[simp, grind =] theorem phiLtsDerivMap_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (D : ltsDerivSubalgebra tri hT) :
    phiLtsDerivMap tri hT b D = phiBilinForm b D.1 := rfl

/-- The submodule of `b`-skew derivations in `ltsDerivSubalgebra tri hT`. -/
@[expose] def ltsDerivSkewSubmodule (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) : Submodule R (ltsDerivSubalgebra tri hT) :=
  _root_.LinearMap.ker (phiLtsDerivMap tri hT b)

theorem ltsDerivSkewSubmodule_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (hT : IsLieTripleSystem tri)
    (b : BilinForm R T) :
    ltsDerivSkewSubmodule tri hT b = _root_.LinearMap.ker (phiLtsDerivMap tri hT b) := rfl

@[simp, grind =] theorem mem_ltsDerivSkewSubmodule_iff (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) (D : ltsDerivSubalgebra tri hT) :
    D ∈ ltsDerivSkewSubmodule tri hT b ↔ IsEndSkew b D.1 := by
  simp [ltsDerivSkewSubmodule, _root_.LinearMap.mem_ker, phiBilinForm_eq_zero_iff]

/-- Exactness of `0 → Der_skew(T, b) → Der(T) → BilinForm R T` for a Lie triple system. -/
theorem exact_ltsDerivSkew_phiLtsDerivMap (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) :
    Function.Exact (ltsDerivSkewSubmodule tri hT b).subtype (phiLtsDerivMap tri hT b) := by
  rw [_root_.LinearMap.exact_iff, Submodule.range_subtype]
  rfl

/-- Exactness onto the image `0 → Der_skew(T, b) → Der(T) → Im(Φ) → 0`. -/
theorem exact_ltsDerivSkew_phiLtsDerivMap_rangeRestrict (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) :
    Function.Exact (ltsDerivSkewSubmodule tri hT b).subtype
      (phiLtsDerivMap tri hT b).rangeRestrict := by
  rw [_root_.LinearMap.exact_iff, Submodule.range_subtype]
  ext D; simp [ltsDerivSkewSubmodule, _root_.LinearMap.mem_ker]

/-- Canonical quotient isomorphism `Der(T) ⧸ Der_skew(T, b) ≃ₗ[R] range (phiLtsDerivMap)`. -/
noncomputable def quotientLtsDerivSkewEquivRange (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (hT : IsLieTripleSystem tri) (b : BilinForm R T) :
    (ltsDerivSubalgebra tri hT ⧸ ltsDerivSkewSubmodule tri hT b) ≃ₗ[R]
      _root_.LinearMap.range (phiLtsDerivMap tri hT b) := by
  let _ : AddCommGroup (T →ₗ[R] R) := inferInstance
  let _ : Module R (T →ₗ[R] R) := inferInstance
  let _ : AddCommGroup (BilinForm R T) := inferInstance
  let _ : Module R (BilinForm R T) := inferInstance
  exact _root_.LinearMap.quotKerEquivRange (phiLtsDerivMap tri hT b)

/-- Splitting of the exact sequence `0 → Der_skew(T, b) → Der(T) → Im(Φ) → 0` over a field `K`.
-/
theorem exists_ltsDerivSkewSplitEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (hT : IsLieTripleSystem tri) (b : BilinForm K V) :
    ∃ e : ltsDerivSubalgebra tri hT ≃ₗ[K]
        ltsDerivSkewSubmodule tri hT b × _root_.LinearMap.range (phiLtsDerivMap tri hT b),
      (ltsDerivSkewSubmodule tri hT b).subtype = e.symm.toLinearMap ∘ₗ _root_.LinearMap.inl K _ _ ∧
      (phiLtsDerivMap tri hT b).rangeRestrict = _root_.LinearMap.snd K _ _ ∘ₗ e.toLinearMap := by
  let _ : AddCommGroup (V →ₗ[K] K) := inferInstance
  let _ : Module K (V →ₗ[K] K) := inferInstance
  let _ : AddCommGroup (BilinForm K V) := inferInstance
  let _ : Module K (BilinForm K V) := inferInstance
  have hex := exact_ltsDerivSkew_phiLtsDerivMap_rangeRestrict tri hT b
  obtain ⟨l, hl⟩ := (phiLtsDerivMap tri hT b).rangeRestrict.exists_rightInverse_of_surjective
    (_root_.LinearMap.range_rangeRestrict _)
  exact ⟨(hex.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨l, hl⟩).1,
    (hex.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨l, hl⟩).2⟩

/-- Chosen splitting equivalence `Der(T) ≃ₗ[K] Der_skew(T, b) × Im(Φ)` over a field `K`. -/
noncomputable def ltsDerivSkewSplitEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (hT : IsLieTripleSystem tri) (b : BilinForm K V) :
    ltsDerivSubalgebra tri hT ≃ₗ[K]
      ltsDerivSkewSubmodule tri hT b × _root_.LinearMap.range (phiLtsDerivMap tri hT b) :=
  (exists_ltsDerivSkewSplitEquiv tri hT b).choose

/-- Defining splitting identities for `PaperLib.LinearMap.ltsDerivSkewSplitEquiv`. -/
theorem ltsDerivSkewSplitEquiv_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (hT : IsLieTripleSystem tri) (b : BilinForm K V) :
    (ltsDerivSkewSubmodule tri hT b).subtype =
        (ltsDerivSkewSplitEquiv tri hT b).symm.toLinearMap ∘ₗ _root_.LinearMap.inl K _ _ ∧
      (phiLtsDerivMap tri hT b).rangeRestrict =
        _root_.LinearMap.snd K _ _ ∘ₗ (ltsDerivSkewSplitEquiv tri hT b).toLinearMap :=
  (exists_ltsDerivSkewSplitEquiv tri hT b).choose_spec

end PhiFormAndLTSExact

end PaperLib.LinearMap
