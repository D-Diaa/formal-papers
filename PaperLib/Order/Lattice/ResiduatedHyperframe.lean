module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# Residuated Frames, Galois Algebras, and Residuated Hyperframes

This module develops two-sorted relational semantics for residuated lattices and pointed residuated
lattices via Galatos--Jipsen residuated frames (`ResiduatedLattice.Frame`,
`ResiduatedLattice.PointedFrame`) and Ciabattoni--Galatos--Terui residuated hyperframes
(`ResiduatedLattice.Hyperframe`), establishing nuclear Galois connections, closure operators,
complete Galois residuated lattices $\mathbf{W}^+$, Dedekind--MacNeille and partial-subalgebra frame
embeddings, and the canonical residuated-lattice isomorphism between the Galois algebra of a frame
and the Galois algebra of its disjunctive hyperframe lift.

## Main declarations

* `ResiduatedLattice.Hom`, `ResiduatedLattice.Iso`, `PointedResiduatedLattice.Hom`,
  `PointedResiduatedLattice.Iso`: homomorphisms and isomorphisms of residuated and pointed
  residuated lattices, including `ResiduatedLattice.Iso.ofOrderMulIso` showing that any
  multiplication-preserving order isomorphism automatically preserves `1`, `⊓`, `⊔`, `ldiv`, and
  `rdiv`.
* `Prod.instPointedResiduatedLattice`, `Pi.instPointedResiduatedLattice`: binary and indexed direct
  products of pointed residuated lattices.
* `ResiduatedLattice.Frame`, `ResiduatedLattice.PointedFrame`: nuclear two-sorted frames
  $(W, W', N, \cdot, \bbslash, \sslash, 1)$, polarities `rightPolar` and `leftPolar`, Galois
  closure `closure`, and the Galois algebra `Frame.GaloisAlgebra` equipped with `Lattice`,
  `Monoid`, `ResiduatedLattice`, `CommResiduatedLattice` (when `W` is commutative), and
  `PointedResiduatedLattice` instances.
* `ResiduatedLattice.Frame.ofResiduatedLattice`, `ResiduatedLattice.Frame.ofSubset`: canonical
  self-frame $\mathbf{W}_{\mathbf{A}}$ with order- and residual-preserving principal-downset map,
  and partial-subalgebra frame $\mathbf{W}_{\mathbf{A}, B}$ over `Submonoid.closure B`.
* `ResiduatedLattice.Hyperframe`, `ResiduatedLattice.Hyperframe.toFrame`,
  `ResiduatedLattice.Hyperframe.ofFrame`, `ResiduatedLattice.Hyperframe.galoisIsoOfFrame`:
  residuated hyperframes, associated residuated frame $r(\mathbf{H})$ over `FreeMonoid (W × W')`,
  disjunctive hyperframe $\mathbf{H}_F$ of a frame $F$, and the canonical residuated-lattice
  isomorphism $(\mathbf{H}_F)^+ \simeq \mathbf{W}^+$.
-/

public section

section PointedProducts

instance Prod.instPointedResiduatedLattice {A B : Type*}
    [PaperLib.PointedResiduatedLattice A] [PaperLib.PointedResiduatedLattice B] :
    PaperLib.PointedResiduatedLattice (A × B) where
  zeroPt := (PaperLib.PointedResiduatedLattice.zeroPt, PaperLib.PointedResiduatedLattice.zeroPt)

instance Pi.instPointedResiduatedLattice {ι : Type*} {A : ι → Type*}
    [∀ i, PaperLib.PointedResiduatedLattice (A i)] :
    PaperLib.PointedResiduatedLattice (∀ i, A i) where
  zeroPt := fun _ ↦ PaperLib.PointedResiduatedLattice.zeroPt

end PointedProducts

namespace ResiduatedLattice

section Morphisms

/-- A homomorphism of residuated lattices preserves `1`, `*`, `⊓`, `⊔`, `ldiv`, and `rdiv`. -/
@[ext]
structure Hom (A B : Type*) [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] where
  /-- Underlying function of the residuated-lattice homomorphism. -/
  toFun : A → B
  /-- Preservation of the monoidal identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of monoidal multiplication `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of binary meet `⊓`. -/
  map_inf' : ∀ x y : A, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of binary join `⊔`. -/
  map_sup' : ∀ x y : A, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of left division `ldiv`. -/
  map_ldiv' : ∀ x y : A, toFun (ldiv x y) = ldiv (toFun x) (toFun y)
  /-- Preservation of right division `rdiv`. -/
  map_rdiv' : ∀ x y : A, toFun (rdiv x y) = rdiv (toFun x) (toFun y)

instance Hom.instFunLike (A B : Type*) [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] :
    FunLike (Hom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem Hom.map_one {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) : f 1 = 1 := f.map_one'

@[simp]
theorem Hom.map_mul {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

@[simp]
theorem Hom.map_inf {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

@[simp]
theorem Hom.map_sup {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) (x y : A) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

@[simp]
theorem Hom.map_ldiv {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) (x y : A) : f (ldiv x y) = ldiv (f x) (f y) := f.map_ldiv' x y

@[simp]
theorem Hom.map_rdiv {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) (x y : A) : f (rdiv x y) = rdiv (f x) (f y) := f.map_rdiv' x y

theorem Hom.monotone {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (f : Hom A B) : Monotone f := by
  intro x y hxy
  rw [← sup_eq_right] at hxy ⊢
  rw [← f.map_sup, hxy]

/-- Identity residuated-lattice homomorphism. -/
def Hom.id (A : Type*) [ResiduatedLatticeOps A] : Hom A A where
  toFun := _root_.id
  map_one' := rfl
  map_mul' _ _ := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_ldiv' _ _ := rfl
  map_rdiv' _ _ := rfl

/-- Composition of residuated-lattice homomorphisms. -/
def Hom.comp {A B C : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    [ResiduatedLatticeOps C] (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := g ∘ f
  map_one' := by simp
  map_mul' _ _ := by simp
  map_inf' _ _ := by simp
  map_sup' _ _ := by simp
  map_ldiv' _ _ := by simp
  map_rdiv' _ _ := by simp

/-- An isomorphism of residuated lattices is an order isomorphism preserving all residuated-lattice
operations. -/
structure Iso (A B : Type*) [ResiduatedLatticeOps A] [ResiduatedLatticeOps B] extends A ≃o B where
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of `ldiv`. -/
  map_ldiv' : ∀ x y : A, toFun (ldiv x y) = ldiv (toFun x) (toFun y)
  /-- Preservation of `rdiv`. -/
  map_rdiv' : ∀ x y : A, toFun (rdiv x y) = rdiv (toFun x) (toFun y)

/-- Convert a residuated-lattice isomorphism to a forward homomorphism. -/
def Iso.toHom {A B : Type*} [ResiduatedLatticeOps A] [ResiduatedLatticeOps B]
    (e : Iso A B) : Hom A B where
  toFun := e.toRelIso
  map_one' := e.map_one'
  map_mul' := e.map_mul'
  map_inf' x y := by
    let o : A ≃o B := e.toRelIso
    change o (x ⊓ y) = o x ⊓ o y
    apply le_antisymm
    · exact le_inf (o.monotone inf_le_left) (o.monotone inf_le_right)
    · have h1 : o.symm (o x ⊓ o y) ≤ x :=
        o.map_rel_iff.mp ((o.apply_symm_apply _).le.trans inf_le_left)
      have h2 : o.symm (o x ⊓ o y) ≤ y :=
        o.map_rel_iff.mp ((o.apply_symm_apply _).le.trans inf_le_right)
      have hle := o.map_rel_iff.mpr (le_inf h1 h2)
      rwa [o.apply_symm_apply] at hle
  map_sup' x y := by
    let o : A ≃o B := e.toRelIso
    change o (x ⊔ y) = o x ⊔ o y
    apply le_antisymm
    · have h1 : x ≤ o.symm (o x ⊔ o y) :=
        o.map_rel_iff.mp (by rw [o.apply_symm_apply]; exact le_sup_left)
      have h2 : y ≤ o.symm (o x ⊔ o y) :=
        o.map_rel_iff.mp (by rw [o.apply_symm_apply]; exact le_sup_right)
      have hle := o.map_rel_iff.mpr (sup_le h1 h2)
      rwa [o.apply_symm_apply] at hle
    · exact sup_le (o.monotone le_sup_left) (o.monotone le_sup_right)
  map_ldiv' := e.map_ldiv'
  map_rdiv' := e.map_rdiv'

/-- Any order isomorphism between residuated lattices that preserves multiplication automatically
preserves `1`, `⊓`, `⊔`, `ldiv`, and `rdiv`. -/
def Iso.ofOrderMulIso {A B : Type*} [ResiduatedLattice A] [ResiduatedLattice B]
    (e : A ≃o B) (hmul : ∀ x y : A, e (x * y) = e x * e y) : Iso A B := by
  have h1 : e 1 = 1 := by
    have h := hmul 1 (e.symm 1)
    rw [one_mul, e.apply_symm_apply, mul_one] at h
    exact h.symm
  have hldiv : ∀ x z : A, e (ldiv x z) = ldiv (e x) (e z) := fun x z ↦ by
    apply le_antisymm
    · rw [← mul_le_iff_le_ldiv, ← hmul, e.map_rel_iff]
      exact mul_ldiv_le x z
    · have hmul' : e x * ldiv (e x) (e z) ≤ e z := mul_ldiv_le (e x) (e z)
      have h1 : e (x * e.symm (ldiv (e x) (e z))) ≤ e z := by
        rwa [hmul, e.apply_symm_apply]
      have h2 : e.symm (ldiv (e x) (e z)) ≤ ldiv x z :=
        (mul_le_iff_le_ldiv _ _ _).mp (e.map_rel_iff.mp h1)
      have h3 := e.map_rel_iff.mpr h2
      rwa [e.apply_symm_apply] at h3
  have hrdiv : ∀ z y : A, e (rdiv z y) = rdiv (e z) (e y) := fun z y ↦ by
    apply le_antisymm
    · rw [← mul_le_iff_le_rdiv, ← hmul, e.map_rel_iff]
      exact rdiv_mul_le y z
    · have hmul' : rdiv (e z) (e y) * e y ≤ e z := rdiv_mul_le (e y) (e z)
      have h1 : e (e.symm (rdiv (e z) (e y)) * y) ≤ e z := by
        rwa [hmul, e.apply_symm_apply]
      have h2 : e.symm (rdiv (e z) (e y)) ≤ rdiv z y :=
        (mul_le_iff_le_rdiv _ _ _).mp (e.map_rel_iff.mp h1)
      have h3 := e.map_rel_iff.mpr h2
      rwa [e.apply_symm_apply] at h3
  exact
    { toEquiv := e.toEquiv
      map_rel_iff' := e.map_rel_iff'
      map_one' := h1
      map_mul' := hmul
      map_ldiv' := hldiv
      map_rdiv' := hrdiv }

end Morphisms

end ResiduatedLattice

namespace PointedResiduatedLattice

/-- A homomorphism of pointed residuated lattices ($\mathbf{FL}$-algebras) is a residuated-lattice
homomorphism preserving the distinguished constant `zeroPt`. -/
@[ext]
structure Hom (A B : Type*) [PaperLib.PointedResiduatedLattice A]
    [PaperLib.PointedResiduatedLattice B] extends ResiduatedLattice.Hom A B where
  /-- Preservation of the distinguished constant `zeroPt`. -/
  map_zeroPt' :
    toFun PaperLib.PointedResiduatedLattice.zeroPt = PaperLib.PointedResiduatedLattice.zeroPt

instance Hom.instFunLike (A B : Type*) [PaperLib.PointedResiduatedLattice A]
    [PaperLib.PointedResiduatedLattice B] : FunLike (Hom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨f₀, _⟩
    rcases g with ⟨g₀, _⟩
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem Hom.map_zeroPt {A B : Type*} [PaperLib.PointedResiduatedLattice A]
    [PaperLib.PointedResiduatedLattice B] (f : Hom A B) :
    f PaperLib.PointedResiduatedLattice.zeroPt = PaperLib.PointedResiduatedLattice.zeroPt :=
  f.map_zeroPt'

/-- An isomorphism of pointed residuated lattices ($\mathbf{FL}$-algebras). -/
structure Iso (A B : Type*) [PaperLib.PointedResiduatedLattice A]
    [PaperLib.PointedResiduatedLattice B] extends ResiduatedLattice.Iso A B where
  /-- Preservation of `zeroPt`. -/
  map_zeroPt' :
    toFun PaperLib.PointedResiduatedLattice.zeroPt = PaperLib.PointedResiduatedLattice.zeroPt

end PointedResiduatedLattice

namespace ResiduatedLattice

section FramesAndGaloisAlgebra

/-- A Galatos--Jipsen residuated frame over a monoid `W` and codomain sort `W'`, equipped with a
nuclear relation `rel` and residual actions `ldd` and `rdd`. -/
structure Frame (W W' : Type*) [Monoid W] where
  /-- Binary nuclear relation $N \subseteq W \times W'$. -/
  relSet : Set (W × W')
  /-- Left residual action $\bbslash : W \to W' \to W'$. -/
  ldd : W → W' → W'
  /-- Right residual action $\sslash : W' \to W \to W'$. -/
  rdd : W' → W → W'
  /-- Right nuclearity: $(x \cdot y) \mathrel{N} z \iff x \mathrel{N} (z \sslash y)$. -/
  rel_mul_iff_rdd : ∀ (x y : W) (z : W'), (x * y, z) ∈ relSet ↔ (x, rdd z y) ∈ relSet
  /-- Left nuclearity: $(x \cdot y) \mathrel{N} z \iff y \mathrel{N} (x \bbslash z)$. -/
  rel_mul_iff_ldd : ∀ (x y : W) (z : W'), (x * y, z) ∈ relSet ↔ (y, ldd x z) ∈ relSet

/-- A pointed residuated frame expands a residuated frame with a distinguished element
`zeroElem : W'` interpreting the negation constant $0$. -/
structure PointedFrame (W W' : Type*) [Monoid W] extends Frame W W' where
  /-- Distinguished dual element generating $0 = \{d\}^\triangleleft$ in the Galois algebra. -/
  zeroElem : W'

namespace Frame

variable {W W' : Type*} [Monoid W]

/-- Binary nuclear relation $x \mathrel{N} z$ of a residuated frame. -/
@[expose] def rel (F : Frame W W') (x : W) (z : W') : Prop := (x, z) ∈ F.relSet

/-- Pointwise subset multiplication $X \cdot Y = \{x \cdot y \mid x \in X,\, y \in Y\}$. -/
def setMul (X Y : Set W) : Set W :=
  {w : W | ∃ x ∈ X, ∃ y ∈ Y, x * y = w}

/-- Right subset residual $X \backslash Z = \{y \in W \mid \forall x \in X,\, x \cdot y \in Z\}$. -/
def setLdiv (X Z : Set W) : Set W :=
  {y : W | ∀ x ∈ X, x * y ∈ Z}

/-- Left subset residual $Z / Y = \{x \in W \mid \forall y \in Y,\, x \cdot y \in Z\}$. -/
def setRdiv (Z Y : Set W) : Set W :=
  {x : W | ∀ y ∈ Y, x * y ∈ Z}

/-- Right polarity $X^\triangleright = \{z \in W' \mid \forall x \in X,\, x \mathrel{N} z\}$. -/
def rightPolar (F : Frame W W') (X : Set W) : Set W' :=
  {z : W' | ∀ x ∈ X, F.rel x z}

/-- Left polarity $Y^\triangleleft = \{x \in W \mid \forall z \in Y,\, x \mathrel{N} z\}$. -/
def leftPolar (F : Frame W W') (Y : Set W') : Set W :=
  {x : W | ∀ z ∈ Y, F.rel x z}

/-- Galois closure $\gamma(X) = X^{\triangleright\triangleleft}$ on `Set W`. -/
def closure (F : Frame W W') (X : Set W) : Set W :=
  F.leftPolar (F.rightPolar X)

theorem subset_leftPolar_iff_subset_rightPolar (F : Frame W W') {X : Set W} {Y : Set W'} :
    X ⊆ F.leftPolar Y ↔ Y ⊆ F.rightPolar X :=
  ⟨fun h z hz _ hx ↦ h hx z hz, fun h x hx _ hz ↦ h hz x hx⟩

theorem subset_closure (F : Frame W W') (X : Set W) : X ⊆ F.closure X :=
  fun _ hx _ hz ↦ hz _ hx

theorem rightPolar_anti (F : Frame W W') {X₁ X₂ : Set W} (h : X₁ ⊆ X₂) :
    F.rightPolar X₂ ⊆ F.rightPolar X₁ :=
  fun _ hz x hx ↦ hz x (h hx)

theorem leftPolar_anti (F : Frame W W') {Y₁ Y₂ : Set W'} (h : Y₁ ⊆ Y₂) :
    F.leftPolar Y₂ ⊆ F.leftPolar Y₁ :=
  fun _ hx z hz ↦ hx z (h hz)

theorem closure_mono (F : Frame W W') : Monotone F.closure :=
  fun _ _ h ↦ F.leftPolar_anti (F.rightPolar_anti h)

theorem rightPolar_closure (F : Frame W W') (X : Set W) :
    F.rightPolar (F.closure X) = F.rightPolar X :=
  Set.Subset.antisymm (F.rightPolar_anti (F.subset_closure X))
    fun _ hz _ hx ↦ hx _ hz

theorem closure_leftPolar (F : Frame W W') (Y : Set W') :
    F.closure (F.leftPolar Y) = F.leftPolar Y :=
  Set.Subset.antisymm
    (F.leftPolar_anti fun _ hz _ hx ↦ hx _ hz)
    (F.subset_closure _)

@[simp]
theorem closure_idem (F : Frame W W') (X : Set W) :
    F.closure (F.closure X) = F.closure X :=
  F.closure_leftPolar (F.rightPolar X)

theorem closure_inter (F : Frame W W') {X Y : Set W} (hX : F.closure X = X)
    (hY : F.closure Y = Y) : F.closure (X ∩ Y) = X ∩ Y := by
  apply Set.Subset.antisymm _ (F.subset_closure _)
  refine Set.subset_inter ?_ ?_
  · exact (F.closure_mono Set.inter_subset_left).trans hX.le
  · exact (F.closure_mono Set.inter_subset_right).trans hY.le

/-- Nuclearity shift law: $\gamma(X) \cdot \gamma(Y) \subseteq \gamma(X \cdot Y)$. -/
theorem setMul_closure_subset_closure_setMul (F : Frame W W') (X Y : Set W) :
    setMul (F.closure X) (F.closure Y) ⊆ F.closure (setMul X Y) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ z hz
  have h₁ : ∀ x₀ ∈ X, F.ldd x₀ z ∈ F.rightPolar Y := by
    intro x₀ hx₀ y₀ hy₀
    exact (F.rel_mul_iff_ldd x₀ y₀ z).mp (hz (x₀ * y₀) ⟨x₀, hx₀, y₀, hy₀, rfl⟩)
  have h₂ : F.rdd z y ∈ F.rightPolar X := by
    intro x₀ hx₀
    exact (F.rel_mul_iff_rdd x₀ y z).mp ((F.rel_mul_iff_ldd x₀ y z).mpr (hy _ (h₁ x₀ hx₀)))
  exact (F.rel_mul_iff_rdd x y z).mpr (hx _ h₂)

theorem closure_setMul_closure (F : Frame W W') (X Y : Set W) :
    F.closure (setMul (F.closure X) (F.closure Y)) = F.closure (setMul X Y) := by
  apply Set.Subset.antisymm
  · rw [← F.closure_idem (setMul X Y)]
    exact F.closure_mono (F.setMul_closure_subset_closure_setMul X Y)
  · exact F.closure_mono fun _ ⟨x, hx, y, hy, hxy⟩ ↦
      ⟨x, F.subset_closure X hx, y, F.subset_closure Y hy, hxy⟩

theorem closure_setLdiv (F : Frame W W') (X : Set W) {Z : Set W} (hZ : F.closure Z = Z) :
    F.closure (setLdiv X Z) = setLdiv X Z := by
  apply Set.Subset.antisymm _ (F.subset_closure _)
  intro y hy x hx
  rw [← hZ]
  intro z hz
  apply (F.rel_mul_iff_ldd x y z).mpr
  apply hy (F.ldd x z)
  intro y₀ hy₀
  apply (F.rel_mul_iff_ldd x y₀ z).mp
  have hxy₀ : x * y₀ ∈ Z := hy₀ x hx
  rw [← hZ] at hxy₀
  exact hxy₀ z hz

theorem closure_setRdiv (F : Frame W W') {Z : Set W} (hZ : F.closure Z = Z) (Y : Set W) :
    F.closure (setRdiv Z Y) = setRdiv Z Y := by
  apply Set.Subset.antisymm _ (F.subset_closure _)
  intro x hx y hy
  rw [← hZ]
  intro z hz
  apply (F.rel_mul_iff_rdd x y z).mpr
  apply hx (F.rdd z y)
  intro x₀ hx₀
  apply (F.rel_mul_iff_rdd x₀ y z).mp
  have hx₀y : x₀ * y ∈ Z := hx₀ y hy
  rw [← hZ] at hx₀y
  exact hx₀y z hz

private lemma setMul_assoc (A B C : Set W) : setMul (setMul A B) C = setMul A (setMul B C) := by
  ext w
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩

private lemma setMul_singleton_one_left (X : Set W) : setMul {1} X = X := by
  ext w
  constructor
  · rintro ⟨_, rfl, y, hy, rfl⟩; simpa using hy
  · intro hw; exact ⟨1, rfl, w, hw, one_mul w⟩

private lemma setMul_singleton_one_right (X : Set W) : setMul X {1} = X := by
  ext w
  constructor
  · rintro ⟨x, hx, _, rfl, rfl⟩; simpa using hx
  · intro hw; exact ⟨w, hw, 1, rfl, mul_one w⟩

/-- The Galois algebra $\mathbf{W}^+ = \{X \subseteq W \mid \gamma(X) = X\}$ of closed subsets of a
residuated frame `F`. -/
@[ext]
structure GaloisAlgebra (F : Frame W W') where
  /-- Underlying subset of `W`. -/
  carrier : Set W
  /-- Galois closedness $\gamma(X) = X$. -/
  closure_eq : F.closure carrier = carrier

instance GaloisAlgebra.instSetLike (F : Frame W W') : SetLike F.GaloisAlgebra W where
  coe X := X.carrier
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem GaloisAlgebra.mem_mk {F : Frame W W'} {X : Set W} {hX : F.closure X = X} {w : W} :
    w ∈ (⟨X, hX⟩ : F.GaloisAlgebra) ↔ w ∈ X := Iff.rfl

@[simp]
theorem GaloisAlgebra.coe_mk {F : Frame W W'} (X : Set W) (hX : F.closure X = X) :
    ((⟨X, hX⟩ : F.GaloisAlgebra) : Set W) = X := rfl

instance GaloisAlgebra.instLattice (F : Frame W W') : Lattice F.GaloisAlgebra where
  le X Y := X.carrier ⊆ Y.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := GaloisAlgebra.ext (Set.Subset.antisymm h₁ h₂)
  inf X Y := ⟨X.carrier ∩ Y.carrier, F.closure_inter X.closure_eq Y.closure_eq⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup X Y := ⟨F.closure (X.carrier ∪ Y.carrier), F.closure_idem _⟩
  le_sup_left X Y := Set.subset_union_left.trans (F.subset_closure (X.carrier ∪ Y.carrier))
  le_sup_right X Y := Set.subset_union_right.trans (F.subset_closure (X.carrier ∪ Y.carrier))
  sup_le X Y Z hX hY := by
    change F.closure (X.carrier ∪ Y.carrier) ⊆ Z.carrier
    rw [← Z.closure_eq]
    exact F.closure_mono (Set.union_subset hX hY)

theorem GaloisAlgebra.le_iff {F : Frame W W'} {X Y : F.GaloisAlgebra} :
    X ≤ Y ↔ (X : Set W) ⊆ (Y : Set W) := Iff.rfl

instance GaloisAlgebra.instMonoid (F : Frame W W') : Monoid F.GaloisAlgebra where
  one := ⟨F.closure {1}, F.closure_idem {1}⟩
  mul X Y := ⟨F.closure (setMul X.carrier Y.carrier), F.closure_idem _⟩
  mul_assoc X Y Z := by
    apply GaloisAlgebra.ext
    change F.closure (setMul (F.closure (setMul X.carrier Y.carrier)) Z.carrier) =
      F.closure (setMul X.carrier (F.closure (setMul Y.carrier Z.carrier)))
    calc
      F.closure (setMul (F.closure (setMul X.carrier Y.carrier)) Z.carrier)
          = F.closure (setMul (F.closure (setMul X.carrier Y.carrier)) (F.closure Z.carrier)) := by
            rw [Z.closure_eq]
      _ = F.closure (setMul (setMul X.carrier Y.carrier) Z.carrier) := F.closure_setMul_closure _ _
      _ = F.closure (setMul X.carrier (setMul Y.carrier Z.carrier)) := by rw [setMul_assoc]
      _ = F.closure (setMul (F.closure X.carrier) (F.closure (setMul Y.carrier Z.carrier))) :=
          (F.closure_setMul_closure _ _).symm
      _ = F.closure (setMul X.carrier (F.closure (setMul Y.carrier Z.carrier))) := by
          rw [X.closure_eq]
  one_mul X := by
    apply GaloisAlgebra.ext
    change F.closure (setMul (F.closure {1}) X.carrier) = X.carrier
    calc
      F.closure (setMul (F.closure {1}) X.carrier)
          = F.closure (setMul (F.closure {1}) (F.closure X.carrier)) := by rw [X.closure_eq]
      _ = F.closure (setMul {1} X.carrier) := F.closure_setMul_closure _ _
      _ = F.closure X.carrier := by rw [setMul_singleton_one_left]
      _ = X.carrier := X.closure_eq
  mul_one X := by
    apply GaloisAlgebra.ext
    change F.closure (setMul X.carrier (F.closure {1})) = X.carrier
    calc
      F.closure (setMul X.carrier (F.closure {1}))
          = F.closure (setMul (F.closure X.carrier) (F.closure {1})) := by rw [X.closure_eq]
      _ = F.closure (setMul X.carrier {1}) := F.closure_setMul_closure _ _
      _ = F.closure X.carrier := by rw [setMul_singleton_one_right]
      _ = X.carrier := X.closure_eq

@[simp]
theorem GaloisAlgebra.coe_mul {F : Frame W W'} (X Y : F.GaloisAlgebra) :
    ((X * Y : F.GaloisAlgebra) : Set W) = F.closure (setMul X Y) := rfl

/-- The Galois algebra $\mathbf{W}^+$ of any residuated frame is a residuated lattice. -/
instance GaloisAlgebra.instResiduatedLattice (F : Frame W W') :
    ResiduatedLattice F.GaloisAlgebra where
  ldiv X Z := ⟨setLdiv X.carrier Z.carrier, F.closure_setLdiv X.carrier Z.closure_eq⟩
  rdiv Z Y := ⟨setRdiv Z.carrier Y.carrier, F.closure_setRdiv Z.closure_eq Y.carrier⟩
  mul_le_iff_le_rdiv X Y Z := by
    constructor
    · intro h x hx y hy
      exact h ((F.subset_closure _) ⟨x, hx, y, hy, rfl⟩)
    · intro h
      change F.closure (setMul X.carrier Y.carrier) ⊆ Z.carrier
      rw [← Z.closure_eq]
      refine F.closure_mono ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact h hx y hy
  mul_le_iff_le_ldiv X Y Z := by
    constructor
    · intro h y hy x hx
      exact h ((F.subset_closure _) ⟨x, hx, y, hy, rfl⟩)
    · intro h
      change F.closure (setMul X.carrier Y.carrier) ⊆ Z.carrier
      rw [← Z.closure_eq]
      refine F.closure_mono ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact h hy x hx

/-- When the underlying monoid `W` is commutative, the Galois algebra $\mathbf{W}^+$ is a
commutative residuated lattice. -/
instance GaloisAlgebra.instCommResiduatedLattice {M : Type*} [CommMonoid M] (F : Frame M W') :
    CommResiduatedLattice F.GaloisAlgebra where
  mul_comm X Y := by
    apply GaloisAlgebra.ext
    change F.closure (setMul X.carrier Y.carrier) = F.closure (setMul Y.carrier X.carrier)
    congr 1
    ext w
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, mul_comm y x⟩
    · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, hx, y, hy, mul_comm x y⟩
  himp X Z := ⟨setLdiv X.carrier Z.carrier, F.closure_setLdiv X.carrier Z.closure_eq⟩
  mul_le_iff_le_himp := mul_le_iff_le_ldiv _ _ _

/-- Canonical self-frame $\mathbf{W}_{\mathbf{A}}$ of a residuated lattice `A`. -/
def ofResiduatedLattice (A : Type*) [ResiduatedLattice A] : Frame A A where
  relSet := {p : A × A | p.1 ≤ p.2}
  ldd := ldiv
  rdd := rdiv
  rel_mul_iff_rdd := mul_le_iff_le_rdiv
  rel_mul_iff_ldd := mul_le_iff_le_ldiv

/-- Principal closed downset $\{x \in A \mid x \le a\} = \{a\}^\triangleleft$ in
`(Frame.ofResiduatedLattice A).GaloisAlgebra`. -/
def principalClosed {A : Type*} [ResiduatedLattice A] (a : A) :
    (ofResiduatedLattice A).GaloisAlgebra :=
  ⟨(ofResiduatedLattice A).leftPolar {a}, (ofResiduatedLattice A).closure_leftPolar {a}⟩

@[simp]
theorem mem_principalClosed_iff {A : Type*} [ResiduatedLattice A] {x a : A} :
    x ∈ principalClosed a ↔ x ≤ a := by
  change (∀ z ∈ ({a} : Set A), x ≤ z) ↔ x ≤ a
  simp

@[simp]
theorem principalClosed_le_iff {A : Type*} [ResiduatedLattice A] {a b : A} :
    principalClosed a ≤ principalClosed b ↔ a ≤ b := by
  rw [GaloisAlgebra.le_iff]
  constructor
  · intro h
    exact mem_principalClosed_iff.mp (h (mem_principalClosed_iff.mpr le_rfl))
  · intro h x hx
    exact mem_principalClosed_iff.mpr ((mem_principalClosed_iff.mp hx).trans h)

theorem principalClosed_injective (A : Type*) [ResiduatedLattice A] :
    Function.Injective (principalClosed (A := A)) :=
  fun _ _ h ↦ le_antisymm (principalClosed_le_iff.mp h.le) (principalClosed_le_iff.mp h.ge)

/-- Partial-subalgebra residuated frame $\mathbf{W}_{\mathbf{A}, B}$ associated to a subset
`B : Set A` of a residuated lattice `A`, with monoid `Submonoid.closure B` and dual sort
`Submonoid.closure B × B × Submonoid.closure B`. -/
def ofSubset (A : Type*) [ResiduatedLattice A] (B : Set A) :
    Frame (Submonoid.closure B) (Submonoid.closure B × B × Submonoid.closure B) where
  relSet := {p | (p.2.1 : A) * (p.1 : A) * (p.2.2.2 : A) ≤ (p.2.2.1 : A)}
  ldd x z := (z.1 * x, z.2.1, z.2.2)
  rdd z y := (z.1, z.2.1, y * z.2.2)
  rel_mul_iff_rdd x y z := by
    change (z.1 : A) * ((x : A) * (y : A)) * (z.2.2 : A) ≤ (z.2.1 : A) ↔
      (z.1 : A) * (x : A) * ((y : A) * (z.2.2 : A)) ≤ (z.2.1 : A)
    simp only [mul_assoc]
  rel_mul_iff_ldd x y z := by
    change (z.1 : A) * ((x : A) * (y : A)) * (z.2.2 : A) ≤ (z.2.1 : A) ↔
      ((z.1 : A) * (x : A)) * (y : A) * (z.2.2 : A) ≤ (z.2.1 : A)
    simp only [mul_assoc]

end Frame

instance PointedFrame.instPointedResiduatedLatticeGalois {W W' : Type*} [Monoid W]
    (PF : PointedFrame W W') : PaperLib.PointedResiduatedLattice PF.toFrame.GaloisAlgebra where
  zeroPt := ⟨PF.toFrame.leftPolar {PF.zeroElem}, PF.toFrame.closure_leftPolar _⟩

end FramesAndGaloisAlgebra

section Hyperframes

/-- A Ciabattoni--Galatos--Terui residuated hyperframe over a monoid `W` and codomain sort `W'`. -/
structure Hyperframe (W W' : Type*) [Monoid W] where
  /-- Hypersequent validity set $\Vdash h$ on lists of pairs `(x, z) : W × W'`. -/
  valid : Set (List (W × W'))
  /-- Left residual action $\bbslash : W \to W' \to W'$. -/
  ldd : W → W' → W'
  /-- Right residual action $\sslash : W' \to W \to W'$. -/
  rdd : W' → W → W'
  /-- Left nuclearity in context: $\Vdash h \mid x \cdot y \rightharpoonup z \iff
  \Vdash h \mid y \rightharpoonup x \bbslash z$. -/
  nuclear_ldd : ∀ (h : List (W × W')) (x y : W) (z : W'),
    (h ++ [(x * y, z)]) ∈ valid ↔ (h ++ [(y, ldd x z)]) ∈ valid
  /-- Right nuclearity in context: $\Vdash h \mid x \cdot y \rightharpoonup z \iff
  \Vdash h \mid x \rightharpoonup z \sslash y$. -/
  nuclear_rdd : ∀ (h : List (W × W')) (x y : W) (z : W'),
    (h ++ [(x * y, z)]) ∈ valid ↔ (h ++ [(x, rdd z y)]) ∈ valid
  /-- External weakening (EW): $\Vdash h \implies \Vdash h \mid g$. -/
  ext_weakening : ∀ (h g : List (W × W')), h ∈ valid → (h ++ g) ∈ valid
  /-- External contraction (EC): $\Vdash h \mid g \mid g \implies \Vdash h \mid g$. -/
  ext_contraction : ∀ (h g : List (W × W')), (h ++ g ++ g) ∈ valid → (h ++ g) ∈ valid
  /-- Multiset / permutation invariance of hypersequent contexts. -/
  perm_invariant : ∀ {h₁ h₂ : List (W × W')}, h₁.Perm h₂ → (h₁ ∈ valid ↔ h₂ ∈ valid)

namespace Hyperframe

variable {W W' : Type*} [Monoid W]

/-- Hypersequent validity predicate $\Vdash h$ on lists of pairs `(x, z) : W × W'`. -/
@[expose] def holds (H : Hyperframe W W') (h : List (W × W')) : Prop := h ∈ H.valid

/-- Associated residuated frame $r(\mathbf{H})$ of a residuated hyperframe $\mathbf{H}$, with
hypercontext monoid `FreeMonoid (W × W')`. -/
def toFrame (H : Hyperframe W W') :
    Frame (FreeMonoid (W × W') × W) (FreeMonoid (W × W') × W') where
  relSet := {r | H.holds (r.1.1.toList ++ r.2.1.toList ++ [(r.1.2, r.2.2)])}
  ldd p q := (p.1 * q.1, H.ldd p.2 q.2)
  rdd q p := (q.1 * p.1, H.rdd q.2 p.2)
  rel_mul_iff_rdd p₁ p₂ q := by
    rcases p₁ with ⟨hx, x⟩
    rcases p₂ with ⟨hy, y⟩
    rcases q with ⟨hz, z⟩
    change H.holds ((hx * hy).toList ++ hz.toList ++ [(x * y, z)]) ↔
      H.holds (hx.toList ++ (hz * hy).toList ++ [(x, H.rdd z y)])
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    have hperm : ((hx.toList ++ hy.toList) ++ hz.toList ++ [(x * y, z)]).Perm
        ((hx.toList ++ (hz.toList ++ hy.toList)) ++ [(x * y, z)]) := by
      refine List.Perm.append_right [(x * y, z)] ?_
      rw [List.append_assoc]
      exact List.Perm.append_left hx.toList List.perm_append_comm
    exact (H.perm_invariant hperm).trans
      (H.nuclear_rdd (hx.toList ++ (hz.toList ++ hy.toList)) x y z)
  rel_mul_iff_ldd p₁ p₂ q := by
    rcases p₁ with ⟨hx, x⟩
    rcases p₂ with ⟨hy, y⟩
    rcases q with ⟨hz, z⟩
    change H.holds ((hx * hy).toList ++ hz.toList ++ [(x * y, z)]) ↔
      H.holds (hy.toList ++ (hx * hz).toList ++ [(y, H.ldd x z)])
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    have hperm : ((hx.toList ++ hy.toList) ++ hz.toList ++ [(x * y, z)]).Perm
        ((hy.toList ++ (hx.toList ++ hz.toList)) ++ [(x * y, z)]) := by
      refine List.Perm.append_right [(x * y, z)] ?_
      exact (List.perm_append_comm.append_right hz.toList).trans
        (List.Perm.of_eq (List.append_assoc hy.toList hx.toList hz.toList))
    exact (H.perm_invariant hperm).trans
      (H.nuclear_ldd (hy.toList ++ (hx.toList ++ hz.toList)) x y z)

/-- The Galois algebra $\mathbf{H}^+ \coloneqq (r(\mathbf{H}))^+$ of a residuated hyperframe. -/
abbrev GaloisAlgebra (H : Hyperframe W W') : Type _ :=
  H.toFrame.GaloisAlgebra

/-- Disjunctive hyperframe $\mathbf{H}_F$ induced by a residuated frame `F`, where
$\Vdash a_1 \rightharpoonup z_1 \mid \cdots \mid a_n \rightharpoonup z_n \iff \exists i,\,
a_i \mathrel{N} z_i$. -/
def ofFrame (F : Frame W W') : Hyperframe W W' where
  valid := {h | ∃ p ∈ h, F.rel p.1 p.2}
  ldd := F.ldd
  rdd := F.rdd
  nuclear_ldd h x y z := by
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨p, hp | rfl, hrel⟩
      · exact ⟨p, Or.inl hp, hrel⟩
      · exact ⟨(y, F.ldd x z), Or.inr rfl, (F.rel_mul_iff_ldd x y z).mp hrel⟩
    · rintro ⟨p, hp | rfl, hrel⟩
      · exact ⟨p, Or.inl hp, hrel⟩
      · exact ⟨(x * y, z), Or.inr rfl, (F.rel_mul_iff_ldd x y z).mpr hrel⟩
  nuclear_rdd h x y z := by
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨p, hp | rfl, hrel⟩
      · exact ⟨p, Or.inl hp, hrel⟩
      · exact ⟨(x, F.rdd z y), Or.inr rfl, (F.rel_mul_iff_rdd x y z).mp hrel⟩
    · rintro ⟨p, hp | rfl, hrel⟩
      · exact ⟨p, Or.inl hp, hrel⟩
      · exact ⟨(x * y, z), Or.inr rfl, (F.rel_mul_iff_rdd x y z).mpr hrel⟩
  ext_weakening h g := by
    rintro ⟨p, hp, hrel⟩
    exact ⟨p, List.mem_append_left g hp, hrel⟩
  ext_contraction h g := by
    rintro ⟨p, hp, hrel⟩
    rcases List.mem_append.mp hp with hpg | hg
    · exact ⟨p, hpg, hrel⟩
    · exact ⟨p, List.mem_append_right h hg, hrel⟩
  perm_invariant hperm :=
    ⟨fun ⟨p, hp, hrel⟩ ↦ ⟨p, hperm.subset hp, hrel⟩,
     fun ⟨p, hp, hrel⟩ ↦ ⟨p, hperm.symm.subset hp, hrel⟩⟩

private lemma ofFrame_rel_iff (F : Frame W W') (hc gc : FreeMonoid (W × W')) (a : W) (z : W') :
    (ofFrame F).toFrame.rel (hc, a) (gc, z) ↔
      (ofFrame F).holds hc.toList ∨ (ofFrame F).holds gc.toList ∨ F.rel a z := by
  change (∃ p ∈ hc.toList ++ gc.toList ++ [(a, z)], F.rel p.1 p.2) ↔ _
  simp only [holds, ofFrame, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨p, (hp₁ | hp₂) | rfl, hrel⟩
    · exact Or.inl ⟨p, hp₁, hrel⟩
    · exact Or.inr (Or.inl ⟨p, hp₂, hrel⟩)
    · exact Or.inr (Or.inr hrel)
  · rintro (⟨p, hp, hrel⟩ | ⟨p, hp, hrel⟩ | hrel)
    · exact ⟨p, Or.inl (Or.inl hp), hrel⟩
    · exact ⟨p, Or.inl (Or.inr hp), hrel⟩
    · exact ⟨(a, z), Or.inr rfl, hrel⟩

private lemma not_ofFrame_holds_one (F : Frame W W') :
    ¬ (ofFrame F).holds (1 : FreeMonoid (W × W')).toList := by
  rw [FreeMonoid.toList_one]
  rintro ⟨_, ⟨⟩, _⟩

/-- Canonical residuated-lattice isomorphism $X \mapsto (T \times W) \cup (H \times X)$ between the
Galois algebra of a residuated frame `F` and the Galois algebra of its disjunctive hyperframe
`Hyperframe.ofFrame F`. -/
def galoisIsoOfFrame (F : Frame W W') :
    ResiduatedLattice.Iso F.GaloisAlgebra (ofFrame F).GaloisAlgebra := by
  let RF := (ofFrame F).toFrame
  let T : Set (FreeMonoid (W × W')) := {c | (ofFrame F).holds c.toList}
  let liftSet (X : Set W) : Set (FreeMonoid (W × W') × W) :=
    {p | p.1 ∈ T ∨ p.2 ∈ X}
  have h1_not_T : (1 : FreeMonoid (W × W')) ∉ T := not_ofFrame_holds_one F
  have hT_mem_closure : ∀ (S : Set (FreeMonoid (W × W') × W)) (hc : FreeMonoid (W × W')) (a : W),
      hc ∈ T → (hc, a) ∈ RF.closure S := by
    intro S hc a hhc ⟨gc, z⟩ _
    exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inl hhc)
  have hclosure_lift : ∀ X : Set W, RF.closure (liftSet X) = liftSet (F.closure X) := by
    intro X
    apply Set.Subset.antisymm
    · rintro ⟨hc, a⟩ hcl
      by_cases hhc : hc ∈ T
      · exact Or.inl hhc
      · right
        intro z hz
        have hpol : ((1 : FreeMonoid (W × W')), z) ∈ RF.rightPolar (liftSet X) := by
          rintro ⟨hc', x⟩ (hhc' | hx)
          · exact (ofFrame_rel_iff F hc' 1 x z).mpr (Or.inl hhc')
          · exact (ofFrame_rel_iff F hc' 1 x z).mpr (Or.inr (Or.inr (hz x hx)))
        rcases (ofFrame_rel_iff F hc 1 a z).mp (hcl _ hpol) with h1 | h2 | h3
        · exact False.elim (hhc h1)
        · exact False.elim (h1_not_T h2)
        · exact h3
    · rintro ⟨hc, a⟩ (hhc | ha)
      · exact hT_mem_closure (liftSet X) hc a hhc
      · rintro ⟨gc, z⟩ hpol
        by_cases hgc : gc ∈ T
        · exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inr (Or.inl hgc))
        · apply (ofFrame_rel_iff F hc gc a z).mpr
          right; right
          apply ha z
          intro x hx
          have hrel := hpol (1, x) (Or.inr hx)
          rcases (ofFrame_rel_iff F 1 gc x z).mp hrel with h1 | h2 | h3
          · exact False.elim (h1_not_T h1)
          · exact False.elim (hgc h2)
          · exact h3
  let toFun (X : F.GaloisAlgebra) : RF.GaloisAlgebra :=
    ⟨liftSet X.carrier, by rw [hclosure_lift, X.closure_eq]⟩
  let invFun (S : RF.GaloisAlgebra) : F.GaloisAlgebra :=
    ⟨{a : W | ((1 : FreeMonoid (W × W')), a) ∈ S.carrier}, by
      apply Set.Subset.antisymm _ (F.subset_closure _)
      intro a ha
      change ((1 : FreeMonoid (W × W')), a) ∈ S.carrier
      rw [← S.closure_eq]
      rintro ⟨gc, z⟩ hpol
      by_cases hgc : gc ∈ T
      · exact (ofFrame_rel_iff F 1 gc a z).mpr (Or.inr (Or.inl hgc))
      · apply (ofFrame_rel_iff F 1 gc a z).mpr
        right; right
        apply ha z
        intro x hx
        rcases (ofFrame_rel_iff F 1 gc x z).mp (hpol (1, x) hx) with h1 | h2 | h3
        · exact False.elim (h1_not_T h1)
        · exact False.elim (hgc h2)
        · exact h3⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro X
    apply Frame.GaloisAlgebra.ext
    ext a
    change ((1 : FreeMonoid (W × W')) ∈ T ∨ a ∈ X.carrier) ↔ a ∈ X.carrier
    exact ⟨fun h ↦ h.resolve_left h1_not_T, Or.inr⟩
  have hright : Function.RightInverse invFun toFun := by
    intro S
    apply Frame.GaloisAlgebra.ext
    ext ⟨hc, a⟩
    change (hc ∈ T ∨ ((1 : FreeMonoid (W × W')), a) ∈ S.carrier) ↔ (hc, a) ∈ S.carrier
    constructor
    · rintro (hhc | h1a)
      · rw [← S.closure_eq]; exact hT_mem_closure S.carrier hc a hhc
      · rw [← S.closure_eq] at h1a ⊢
        rintro ⟨gc, z⟩ hpol
        by_cases hgc : gc ∈ T
        · exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inr (Or.inl hgc))
        · rcases (ofFrame_rel_iff F 1 gc a z).mp (h1a _ hpol) with h1 | h2 | h3
          · exact False.elim (h1_not_T h1)
          · exact False.elim (hgc h2)
          · exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inr (Or.inr h3))
    · intro hmem
      by_cases hhc : hc ∈ T
      · exact Or.inl hhc
      · right
        rw [← S.closure_eq] at hmem ⊢
        rintro ⟨gc, z⟩ hpol
        by_cases hgc : gc ∈ T
        · exact (ofFrame_rel_iff F 1 gc a z).mpr (Or.inr (Or.inl hgc))
        · rcases (ofFrame_rel_iff F hc gc a z).mp (hmem _ hpol) with h1 | h2 | h3
          · exact False.elim (hhc h1)
          · exact False.elim (hgc h2)
          · exact (ofFrame_rel_iff F 1 gc a z).mpr (Or.inr (Or.inr h3))
  let oIso : F.GaloisAlgebra ≃o RF.GaloisAlgebra :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro X Y
        rw [Frame.GaloisAlgebra.le_iff, Frame.GaloisAlgebra.le_iff]
        constructor
        · intro h a ha
          rcases h (show ((1 : FreeMonoid (W × W')), a) ∈ liftSet X.carrier from Or.inr ha) with
              h1 | hy
          · exact False.elim (h1_not_T h1)
          · exact hy
        · rintro h ⟨hc, a⟩ (hhc | ha)
          · exact Or.inl hhc
          · exact Or.inr (h ha) }
  refine Iso.ofOrderMulIso oIso fun X Y ↦ ?_
  apply Frame.GaloisAlgebra.ext
  change liftSet (F.closure (Frame.setMul X.carrier Y.carrier)) =
    RF.closure (Frame.setMul (liftSet X.carrier) (liftSet Y.carrier))
  rw [← hclosure_lift (Frame.setMul X.carrier Y.carrier)]
  apply Set.Subset.antisymm
  · rintro ⟨hc, a⟩ hcl
    by_cases hhc : hc ∈ T
    · exact hT_mem_closure _ hc a hhc
    · rintro ⟨gc, z⟩ hpol
      by_cases hgc : gc ∈ T
      · exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inr (Or.inl hgc))
      · have hpol' : ((1 : FreeMonoid (W × W')), z) ∈
            RF.rightPolar (liftSet (Frame.setMul X.carrier Y.carrier)) := by
          rintro ⟨hc', u⟩ (hhc' | ⟨x, hx, y, hy, rfl⟩)
          · exact (ofFrame_rel_iff F hc' 1 u z).mpr (Or.inl hhc')
          · have hmem_mul : ((1 : FreeMonoid (W × W')), x * y) ∈
                Frame.setMul (liftSet X.carrier) (liftSet Y.carrier) :=
              ⟨(1, x), Or.inr hx, (1, y), Or.inr hy, by ext <;> simp⟩
            rcases (ofFrame_rel_iff F 1 gc (x * y) z).mp (hpol _ hmem_mul) with h1 | h2 | h3
            · exact False.elim (h1_not_T h1)
            · exact False.elim (hgc h2)
            · exact (ofFrame_rel_iff F hc' 1 (x * y) z).mpr (Or.inr (Or.inr h3))
        rcases (ofFrame_rel_iff F hc 1 a z).mp (hcl _ hpol') with h1 | h2 | h3
        · exact False.elim (hhc h1)
        · exact False.elim (h1_not_T h2)
        · exact (ofFrame_rel_iff F hc gc a z).mpr (Or.inr (Or.inr h3))
  · refine RF.closure_mono ?_
    rintro _ ⟨⟨hc₁, x⟩, hx, ⟨hc₂, y⟩, hy, rfl⟩
    rcases hx with hhc₁ | hx₁
    · change (ofFrame F).holds (hc₁ * hc₂).toList ∨ _
      rw [FreeMonoid.toList_mul]
      exact Or.inl ((ofFrame F).ext_weakening hc₁.toList hc₂.toList hhc₁)
    · rcases hy with ⟨p, hp, hrel⟩ | hy₁
      · change (ofFrame F).holds (hc₁ * hc₂).toList ∨ _
        rw [FreeMonoid.toList_mul]
        exact Or.inl ⟨p, List.mem_append_right hc₁.toList hp, hrel⟩
      · exact Or.inr ⟨x, hx₁, y, hy₁, rfl⟩

end Hyperframe

end Hyperframes

end ResiduatedLattice
