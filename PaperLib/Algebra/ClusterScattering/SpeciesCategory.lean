module

public import PaperLib.Algebra.ClusterScattering.AcyclicSpecies

/-!
# Species Representation Category: Morphisms, Direct Sums, Subrepresentations, and Exactness

This module develops the concrete category of finite-dimensional representations of an acyclic
$\mathbb{F}_2$-species built in `AcyclicSpecies`: `RepHom`, `RepExt1` functoriality, `RepIso`,
zero and simple representations, binary and finite direct sums (`prodRep`, `piRep`, `powRep`),
subrepresentations, quotients, kernels, images, traces, and short exact sequences (`ShortExact`).

## Main declarations

- `TauCeti.SpeciesRep.RepHom.apply`, `TauCeti.SpeciesRep.RepHom.mk'`,
  `TauCeti.SpeciesRep.RepHom.id`, `TauCeti.SpeciesRep.RepHom.comp`,
  `TauCeti.SpeciesRep.RepHom.postComp`, `TauCeti.SpeciesRep.RepHom.preComp`,
  `TauCeti.SpeciesRep.RepHom.IsMono`, `TauCeti.SpeciesRep.RepHom.IsEpi`,
  `TauCeti.SpeciesRep.RepHom.iter`: species morphism algebra, monomorphisms, epimorphisms, and
  endomorphism iterates.
- `TauCeti.SpeciesRep.cochain0PostComp`, `TauCeti.SpeciesRep.cochain0PreComp`,
  `TauCeti.SpeciesRep.cochain1PostComp`, `TauCeti.SpeciesRep.cochain1PreComp`,
  `TauCeti.SpeciesRep.RepExt1.mk`, `TauCeti.SpeciesRep.RepExt1.postComp`,
  `TauCeti.SpeciesRep.RepExt1.preComp`: cochain and $\mathrm{Ext}^1$ functoriality.
- `TauCeti.SpeciesRep.RepIso`, `TauCeti.SpeciesRep.RepIso.ofBijective`,
  `TauCeti.SpeciesRep.RepIso.homEquivRight`, `TauCeti.SpeciesRep.RepIso.homEquivLeft`,
  `TauCeti.SpeciesRep.RepIso.ext1EquivRight`, `TauCeti.SpeciesRep.RepIso.ext1EquivLeft`:
  isomorphisms of species representations and induced $\mathbb{F}_2$-linear equivalences.
- `TauCeti.SpeciesRep.zeroRep`, `TauCeti.SpeciesRep.simpleRep`, `TauCeti.SpeciesRep.prodRep`,
  `TauCeti.SpeciesRep.piRep`, `TauCeti.SpeciesRep.powRep`, `TauCeti.SpeciesRep.homProdRight`,
  `TauCeti.SpeciesRep.homProdLeft`, `TauCeti.SpeciesRep.ext1ProdRight`,
  `TauCeti.SpeciesRep.ext1ProdLeft`, `TauCeti.SpeciesRep.homPiRight`,
  `TauCeti.SpeciesRep.homPiLeft`, `TauCeti.SpeciesRep.ext1PiRight`,
  `TauCeti.SpeciesRep.ext1PiLeft`: zero, simple, binary, and finite direct-sum constructions.
- `TauCeti.SpeciesRep.Subrep`, `TauCeti.SpeciesRep.Subrep.toRep`,
  `TauCeti.SpeciesRep.Subrep.quotRep`, `TauCeti.SpeciesRep.Subrep.ker`,
  `TauCeti.SpeciesRep.Subrep.im`, `TauCeti.SpeciesRep.Subrep.trace`,
  `TauCeti.SpeciesRep.ShortExact`, `TauCeti.SpeciesRep.ShortExact.dimVec_eq`:
  subrepresentations, quotients, kernels, images, traces, and short exact sequences.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### Morphisms (`RepHom`) and Extensions (`RepExt1`) API -/

namespace RepHom

variable {U V W X : SpeciesRep hB₀}

/-- Vertex component of a species representation morphism. -/
def apply (f : RepHom V W) (i : Fin n) : V.space i →ₗ[VertexField d i] W.space i :=
  f.1 i

/-- Equivariance of a morphism with respect to the species bimodule actions. -/
theorem comm (f : RepHom V W) (i j : Fin n) (r : Fin (speciesMult B₀ d i j))
    (x : EdgeField d i j) (v : V.space i) :
    f.apply j (V.act i j r x v) = W.act i j r x (f.apply i v) := by
  have h0 : coboundary V W f.1 = 0 := f.2
  have h1 := congr_fun (congr_fun (congr_fun h0 i) j) r
  have h2 := congr_arg (fun φ : BilinAct hB₀ i j (V.space i) (W.space j) ↦ φ x v) h1
  simp only [coboundary_apply, Pi.zero_apply, BilinAct.sub_apply,
    BilinAct.compLeft_apply, BilinAct.compRight_apply, BilinAct.zero_apply] at h2
  exact sub_eq_zero.mp h2

/-- Construct a `RepHom` from a family of `VertexField`-linear maps commuting with all actions. -/
def mk' (f : Cochain0 V W)
    (hf : ∀ i j r x v, f j (V.act i j r x v) = W.act i j r x (f i v)) : RepHom V W :=
  ⟨f, by
    rw [LinearMap.mem_ker]
    ext i j r x v
    simp only [coboundary_apply, Pi.zero_apply, BilinAct.sub_apply,
      BilinAct.compLeft_apply, BilinAct.compRight_apply, BilinAct.zero_apply]
    exact sub_eq_zero.mpr (hf i j r x v)⟩

@[simp]
theorem mk'_apply (f : Cochain0 V W)
    (hf : ∀ i j r x v, f j (V.act i j r x v) = W.act i j r x (f i v)) (i : Fin n) :
    (mk' f hf).apply i = f i := rfl

@[ext]
theorem ext {f g : RepHom V W} (h : ∀ i v, f.apply i v = g.apply i v) : f = g := by
  apply Subtype.ext
  funext i
  ext v
  exact h i v

@[simp]
theorem apply_zero (i : Fin n) : (0 : RepHom V W).apply i = 0 := rfl

@[simp]
theorem apply_add (f g : RepHom V W) (i : Fin n) :
    (f + g).apply i = f.apply i + g.apply i := rfl

@[simp]
theorem apply_sub (f g : RepHom V W) (i : Fin n) :
    (f - g).apply i = f.apply i - g.apply i := rfl

@[simp]
theorem apply_neg (f : RepHom V W) (i : Fin n) : (-f).apply i = -f.apply i := rfl

@[simp]
theorem apply_smul (c : ZMod 2) (f : RepHom V W) (i : Fin n) :
    (c • f).apply i = c • f.apply i := rfl

/-- Evaluating a finite sum of morphisms at vertex `i` distributes pointwise. -/
theorem apply_sum {ι : Type*} (s : Finset ι) (f : ι → RepHom V W) (i : Fin n) (v : V.space i) :
    (∑ t ∈ s, f t).apply i v = ∑ t ∈ s, (f t).apply i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Identity morphism of a species representation. -/
def id (V : SpeciesRep hB₀) : RepHom V V :=
  mk' (fun _ ↦ LinearMap.id) (fun _ _ _ _ _ ↦ rfl)

@[simp]
theorem id_apply (V : SpeciesRep hB₀) (i : Fin n) : (id V).apply i = LinearMap.id := rfl

/-- Composition of species representation morphisms. -/
def comp (g : RepHom V W) (f : RepHom U V) : RepHom U W :=
  mk' (fun i ↦ (g.apply i).comp (f.apply i)) fun i j r x u ↦ by
    simp only [LinearMap.comp_apply, f.comm, g.comm]

@[simp]
theorem comp_apply (g : RepHom V W) (f : RepHom U V) (i : Fin n) (u : U.space i) :
    (g.comp f).apply i u = g.apply i (f.apply i u) := rfl

@[simp]
theorem comp_id (f : RepHom V W) : f.comp (id V) = f := by
  ext i v; rfl

@[simp]
theorem id_comp (f : RepHom V W) : (id W).comp f = f := by
  ext i v; rfl

/-- Composition of species representation morphisms is associative. -/
theorem comp_assoc (h : RepHom W X) (g : RepHom V W) (f : RepHom U V) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext i u; rfl

@[simp]
theorem zero_comp (f : RepHom U V) : (0 : RepHom V W).comp f = 0 := by
  ext i u; simp

@[simp]
theorem comp_zero (g : RepHom V W) : g.comp (0 : RepHom U V) = 0 := by
  ext i u; simp

/-- Composition distributes over addition on the left. -/
theorem add_comp (g₁ g₂ : RepHom V W) (f : RepHom U V) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := by
  ext i u; simp

/-- Composition distributes over addition on the right. -/
theorem comp_add (g : RepHom V W) (f₁ f₂ : RepHom U V) :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := by
  ext i u; simp

/-- Composition distributes over subtraction on the left. -/
theorem sub_comp (g₁ g₂ : RepHom V W) (f : RepHom U V) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := by
  ext i u; simp

/-- Composition distributes over subtraction on the right. -/
theorem comp_sub (g : RepHom V W) (f₁ f₂ : RepHom U V) :
    g.comp (f₁ - f₂) = g.comp f₁ - g.comp f₂ := by
  ext i u; simp

/-- Composition is `ZMod 2`-homogeneous on the left. -/
theorem smul_comp (c : ZMod 2) (g : RepHom V W) (f : RepHom U V) :
    (c • g).comp f = c • (g.comp f) := by
  ext i u; simp

/-- Composition is `ZMod 2`-homogeneous on the right. -/
theorem comp_smul (c : ZMod 2) (g : RepHom V W) (f : RepHom U V) :
    g.comp (c • f) = c • (g.comp f) := by
  ext i u
  simp only [comp_apply, apply_smul, LinearMap.smul_apply]
  rw [← algebraMap_smul (VertexField d i) c, map_smul, algebraMap_smul]

/-- Post-composition `g_* : RepHom U V →ₗ[ZMod 2] RepHom U W`. -/
def postComp (g : RepHom V W) : RepHom U V →ₗ[ZMod 2] RepHom U W where
  toFun f := g.comp f
  map_add' := comp_add g
  map_smul' c f := by simp [comp_smul]

/-- Pre-composition `f^* : RepHom V W →ₗ[ZMod 2] RepHom U W`. -/
def preComp (f : RepHom U V) : RepHom V W →ₗ[ZMod 2] RepHom U W where
  toFun g := g.comp f
  map_add' g₁ g₂ := add_comp g₁ g₂ f
  map_smul' c g := by simp [smul_comp]

@[simp]
theorem postComp_apply (g : RepHom V W) (f : RepHom U V) : postComp g f = g.comp f := rfl

@[simp]
theorem preComp_apply (f : RepHom U V) (g : RepHom V W) : preComp f g = g.comp f := rfl

/-- Componentwise injectivity (monomorphism). -/
def IsMono (f : RepHom V W) : Prop :=
  ∀ i : Fin n, Function.Injective (f.apply i)

/-- Componentwise surjectivity (epimorphism). -/
def IsEpi (f : RepHom V W) : Prop :=
  ∀ i : Fin n, Function.Surjective (f.apply i)

/-- Composition of monomorphisms is a monomorphism. -/
theorem isMono_comp {g : RepHom V W} {f : RepHom U V} (hg : g.IsMono) (hf : f.IsMono) :
    (g.comp f).IsMono :=
  fun i ↦ (hg i).comp (hf i)

/-- Composition of epimorphisms is an epimorphism. -/
theorem isEpi_comp {g : RepHom V W} {f : RepHom U V} (hg : g.IsEpi) (hf : f.IsEpi) :
    (g.comp f).IsEpi :=
  fun i ↦ (hg i).comp (hf i)

/-- If `g.comp f` is a monomorphism, then `f` is a monomorphism. -/
theorem isMono_of_comp {g : RepHom V W} {f : RepHom U V} (h : (g.comp f).IsMono) : f.IsMono :=
  fun i ↦ Function.Injective.of_comp (h i)

/-- If `g.comp f` is an epimorphism, then `g` is an epimorphism. -/
theorem isEpi_of_comp {g : RepHom V W} {f : RepHom U V} (h : (g.comp f).IsEpi) : g.IsEpi :=
  fun i ↦ Function.Surjective.of_comp (h i)

/-- Iterated power $f^k$ of an endomorphism. -/
def iter (f : RepHom V V) : ℕ → RepHom V V
  | 0 => id V
  | k + 1 => f.comp (iter f k)

@[simp]
theorem iter_zero (f : RepHom V V) : f.iter 0 = id V := rfl

@[simp]
theorem iter_succ (f : RepHom V V) (k : ℕ) : f.iter (k + 1) = f.comp (f.iter k) := rfl

/-- The first iterate `f.iter 1` equals `f`. -/
theorem iter_one (f : RepHom V V) : f.iter 1 = f := by
  simp

/-- Endomorphism iterates satisfy `f.iter (a + b) = (f.iter a).comp (f.iter b)`. -/
theorem iter_add (f : RepHom V V) (a b : ℕ) : f.iter (a + b) = (f.iter a).comp (f.iter b) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, iter_succ, iter_succ, ih, comp_assoc]

/-- Every iterate `f.iter k` commutes with `f`. -/
theorem iter_comm (f : RepHom V V) (k : ℕ) : (f.iter k).comp f = f.comp (f.iter k) := by
  have h1 := iter_add f k 1
  have h2 := iter_add f 1 k
  rw [add_comm] at h1
  rw [iter_one] at h1 h2
  exact h1.symm.trans h2

/-- A representation with nonzero total dimension has a nonzero identity endomorphism. -/
theorem id_ne_zero_of_totalDim_ne_zero {V : SpeciesRep hB₀} (hV : V.totalDim ≠ 0) :
    id V ≠ 0 := by
  intro h0
  apply hV
  rw [totalDim_eq_zero_iff]
  intro i
  refine ⟨fun x y ↦ ?_⟩
  have hx := congr_arg (fun f : RepHom V V ↦ f.apply i x) h0
  have hy := congr_arg (fun f : RepHom V V ↦ f.apply i y) h0
  simp only [id_apply, LinearMap.id_apply, apply_zero, LinearMap.zero_apply] at hx hy
  exact hx.trans hy.symm

/-- The endomorphism space of a representation with nonzero total dimension has positive
`ZMod 2`-finrank. -/
theorem finrank_end_pos {V : SpeciesRep hB₀} (hV : V.totalDim ≠ 0) :
    0 < Module.finrank (ZMod 2) (RepHom V V) := by
  have hne : id V ≠ 0 := id_ne_zero_of_totalDim_ne_zero hV
  have : Nontrivial (RepHom V V) := ⟨⟨id V, 0, hne⟩⟩
  exact Module.finrank_pos

end RepHom

/-- Post-composition on `Cochain0`. -/
def cochain0PostComp {U V W : SpeciesRep hB₀} (g : RepHom V W) :
    Cochain0 U V →ₗ[ZMod 2] Cochain0 U W where
  toFun f i := (g.apply i).comp (f i)
  map_add' f₁ f₂ := by ext i u; simp
  map_smul' c f := by
    ext i u
    simp only [Pi.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul (VertexField d i) c, map_smul, algebraMap_smul]

/-- Pre-composition on `Cochain0`. -/
def cochain0PreComp {U V W : SpeciesRep hB₀} (f : RepHom U V) :
    Cochain0 V W →ₗ[ZMod 2] Cochain0 U W where
  toFun g i := (g i).comp (f.apply i)
  map_add' g₁ g₂ := by ext i u; simp
  map_smul' c g := by ext i u; simp

/-- Post-composition on `Cochain1`. -/
def cochain1PostComp {U V W : SpeciesRep hB₀} (g : RepHom V W) :
    Cochain1 U V →ₗ[ZMod 2] Cochain1 U W where
  toFun ξ i j r := (ξ i j r).compLeft (g.apply j)
  map_add' ξ₁ ξ₂ := by
    ext i j r x u
    simp [BilinAct.compLeft_apply]
  map_smul' c ξ := by
    ext i j r x u
    simp only [Pi.smul_apply, BilinAct.compLeft_apply, BilinAct.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul (VertexField d j) c, map_smul, algebraMap_smul]

/-- Coordinate evaluation of `cochain1PostComp`. -/
theorem cochain1PostComp_apply {U V W : SpeciesRep hB₀} (g : RepHom V W)
    (ξ : Cochain1 U V) (i j : Fin n) (r : Fin (speciesMult B₀ d i j)) :
    cochain1PostComp g ξ i j r = (ξ i j r).compLeft (g.apply j) := rfl

/-- Pre-composition on `Cochain1`. -/
def cochain1PreComp {U V W : SpeciesRep hB₀} (f : RepHom U V) :
    Cochain1 V W →ₗ[ZMod 2] Cochain1 U W where
  toFun ξ i j r := (ξ i j r).compRight (f.apply i)
  map_add' ξ₁ ξ₂ := by
    ext i j r x u
    simp [BilinAct.compRight_apply]
  map_smul' c ξ := by
    ext i j r x u
    simp [BilinAct.compRight_apply]

/-- Coordinate evaluation of `cochain1PreComp`. -/
theorem cochain1PreComp_apply {U V W : SpeciesRep hB₀} (f : RepHom U V)
    (ξ : Cochain1 V W) (i j : Fin n) (r : Fin (speciesMult B₀ d i j)) :
    cochain1PreComp f ξ i j r = (ξ i j r).compRight (f.apply i) := rfl

/-- Post-composition of 1-cochains intertwines the species coboundary map. -/
theorem cochain1PostComp_coboundary {U V W : SpeciesRep hB₀} (g : RepHom V W) (f : Cochain0 U V) :
    cochain1PostComp g (coboundary U V f) = coboundary U W (cochain0PostComp g f) := by
  ext i j r x u
  simp only [cochain1PostComp_apply, cochain0PostComp, coboundary_apply, LinearMap.coe_mk,
    AddHom.coe_mk, BilinAct.compLeft_apply, BilinAct.compRight_apply, BilinAct.sub_apply, map_sub,
    LinearMap.comp_apply, g.comm]

/-- Pre-composition of 1-cochains intertwines the species coboundary map. -/
theorem cochain1PreComp_coboundary {U V W : SpeciesRep hB₀} (f : RepHom U V) (g : Cochain0 V W) :
    cochain1PreComp f (coboundary V W g) = coboundary U W (cochain0PreComp f g) := by
  ext i j r x u
  simp only [cochain1PreComp_apply, cochain0PreComp, coboundary_apply, LinearMap.coe_mk,
    AddHom.coe_mk, BilinAct.compLeft_apply, BilinAct.compRight_apply, BilinAct.sub_apply,
    LinearMap.comp_apply, f.comm]

namespace RepExt1

variable {U V W X : SpeciesRep hB₀}

/-- Quotient class of a 1-cochain in `RepExt1 V W`. -/
def mk (ξ : Cochain1 V W) : RepExt1 V W :=
  Submodule.Quotient.mk ξ

/-- A 1-cochain represents zero in `RepExt1 V W` iff it lies in the range of `coboundary V W`. -/
theorem mk_eq_zero_iff (ξ : Cochain1 V W) :
    mk ξ = 0 ↔ ∃ f : Cochain0 V W, coboundary V W f = ξ := by
  rw [mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- Passing to quotient classes in `RepExt1 V W` preserves addition. -/
theorem mk_add (ξ₁ ξ₂ : Cochain1 V W) : mk (ξ₁ + ξ₂) = mk ξ₁ + mk ξ₂ :=
  rfl

/-- Post-composition `g_* : RepExt1 U V →ₗ[ZMod 2] RepExt1 U W`. -/
def postComp (g : RepHom V W) : RepExt1 U V →ₗ[ZMod 2] RepExt1 U W :=
  Submodule.mapQ (LinearMap.range (coboundary U V)) (LinearMap.range (coboundary U W))
    (cochain1PostComp g) (by
      rintro _ ⟨f, rfl⟩
      exact ⟨cochain0PostComp g f, (cochain1PostComp_coboundary g f).symm⟩)

/-- Pre-composition `f^* : RepExt1 V W →ₗ[ZMod 2] RepExt1 U W`. -/
def preComp (f : RepHom U V) : RepExt1 V W →ₗ[ZMod 2] RepExt1 U W :=
  Submodule.mapQ (LinearMap.range (coboundary V W)) (LinearMap.range (coboundary U W))
    (cochain1PreComp f) (by
      rintro _ ⟨g, rfl⟩
      exact ⟨cochain0PreComp f g, (cochain1PreComp_coboundary f g).symm⟩)

@[simp]
theorem postComp_mk (g : RepHom V W) (ξ : Cochain1 U V) :
    postComp g (mk ξ) = mk (cochain1PostComp g ξ) := rfl

@[simp]
theorem preComp_mk (f : RepHom U V) (ξ : Cochain1 V W) :
    preComp f (mk ξ) = mk (cochain1PreComp f ξ) := rfl

@[simp]
theorem postComp_id (η : RepExt1 U V) : postComp (RepHom.id V) η = η := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk (cochain1PostComp (RepHom.id V) ξ) = mk ξ
    congr 1

@[simp]
theorem preComp_id (η : RepExt1 V W) : preComp (RepHom.id V) η = η := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk (cochain1PreComp (RepHom.id V) ξ) = mk ξ
    congr 1

/-- Covariant functoriality of `RepExt1.postComp` with respect to composition. -/
theorem postComp_comp (h : RepHom W X) (g : RepHom V W) (η : RepExt1 U V) :
    postComp (h.comp g) η = postComp h (postComp g η) := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk _
    congr 1

/-- Contravariant functoriality of `RepExt1.preComp` with respect to composition. -/
theorem preComp_comp (g : RepHom V W) (f : RepHom U V) (η : RepExt1 W X) :
    preComp (g.comp f) η = preComp f (preComp g η) := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk _
    congr 1

/-- `RepExt1.postComp` and `RepExt1.preComp` commute. -/
theorem postComp_preComp_comm (f : RepHom U V) (g : RepHom W X) (η : RepExt1 V W) :
    postComp g (preComp f η) = preComp f (postComp g η) := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk _
    congr 1

@[simp]
theorem postComp_zero (η : RepExt1 U V) : postComp (0 : RepHom V W) η = 0 := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk 0
    congr 1

@[simp]
theorem preComp_zero (η : RepExt1 V W) : preComp (0 : RepHom U V) η = 0 := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk 0
    congr 1
    ext i j r x u
    simp [cochain1PreComp, BilinAct.compRight_apply]

/-- `RepExt1.postComp` is additive in the morphism argument. -/
theorem postComp_add (g₁ g₂ : RepHom V W) (η : RepExt1 U V) :
    postComp (g₁ + g₂) η = postComp g₁ η + postComp g₂ η := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk _ + mk _
    rw [← mk_add]
    congr 1

/-- `RepExt1.preComp` is additive in the morphism argument. -/
theorem preComp_add (f₁ f₂ : RepHom U V) (η : RepExt1 V W) :
    preComp (f₁ + f₂) η = preComp f₁ η + preComp f₂ η := by
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change mk _ = mk _ + mk _
    rw [← mk_add]
    congr 1
    ext i j r x u
    simp [cochain1PreComp, BilinAct.compRight_apply]

end RepExt1

/-! ### Isomorphisms (`RepIso`) -/

/-- An isomorphism between two representations of the species. -/
structure RepIso (V W : SpeciesRep hB₀) where
  /-- Forward morphism. -/
  toHom : RepHom V W
  /-- Inverse morphism. -/
  invHom : RepHom W V
  /-- Left inverse identity. -/
  inv_comp : invHom.comp toHom = RepHom.id V
  /-- Right inverse identity. -/
  comp_inv : toHom.comp invHom = RepHom.id W

namespace RepIso

variable {U V W X : SpeciesRep hB₀}

/-- Reflexive isomorphism. -/
def refl (V : SpeciesRep hB₀) : RepIso V V where
  toHom := RepHom.id V
  invHom := RepHom.id V
  inv_comp := RepHom.comp_id _
  comp_inv := RepHom.comp_id _

/-- Symmetric isomorphism. -/
def symm (e : RepIso V W) : RepIso W V where
  toHom := e.invHom
  invHom := e.toHom
  inv_comp := e.comp_inv
  comp_inv := e.inv_comp

/-- Transitive composition of isomorphisms. -/
def trans (e₁ : RepIso U V) (e₂ : RepIso V W) : RepIso U W where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  inv_comp := by
    rw [RepHom.comp_assoc, ← RepHom.comp_assoc e₂.invHom, e₂.inv_comp, RepHom.id_comp, e₁.inv_comp]
  comp_inv := by
    rw [RepHom.comp_assoc, ← RepHom.comp_assoc e₁.toHom, e₁.comp_inv, RepHom.id_comp, e₂.comp_inv]

/-- The forward morphism of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
theorem trans_toHom (e₁ : RepIso U V) (e₂ : RepIso V W) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

/-- Vertex-wise linear equivalence induced by a `RepIso`. -/
def toLinearEquiv (e : RepIso V W) (i : Fin n) :
    V.space i ≃ₗ[VertexField d i] W.space i where
  toLinearMap := e.toHom.apply i
  invFun := e.invHom.apply i
  left_inv v := by
    have h := congr_arg (fun f : RepHom V V ↦ f.apply i v) e.inv_comp
    exact h
  right_inv w := by
    have h := congr_arg (fun f : RepHom W W ↦ f.apply i w) e.comp_inv
    exact h

/-- Any bijective species morphism is an isomorphism. -/
def ofBijective (f : RepHom V W) (hm : f.IsMono) (he : f.IsEpi) :
    RepIso V W := by
  let e : ∀ i, V.space i ≃ₗ[VertexField d i] W.space i :=
    fun i ↦ LinearEquiv.ofBijective (f.apply i) ⟨hm i, he i⟩
  refine ⟨f, RepHom.mk' (fun i ↦ (e i).symm.toLinearMap) ?_, ?_, ?_⟩
  · intro i j r x w
    apply hm j
    have h1 : f.apply j ((e j).symm (W.act i j r x w)) = W.act i j r x w := (e j).apply_symm_apply _
    have h2 : f.apply j (V.act i j r x ((e i).symm w)) = W.act i j r x w := by
      rw [f.comm]
      exact congr_arg (W.act i j r x) ((e i).apply_symm_apply w)
    exact h1.trans h2.symm
  · ext i v
    exact (e i).symm_apply_apply v
  · ext i w
    exact (e i).apply_symm_apply w

/-- The forward morphism of `RepIso.ofBijective f hm he` is `f`. -/
theorem ofBijective_toHom (f : RepHom V W) (hm : f.IsMono) (he : f.IsEpi) :
    (ofBijective f hm he).toHom = f := rfl

/-- Isomorphic representations have equal dimension vectors. -/
theorem dimVec_eq (e : RepIso V W) : V.dimVec = W.dimVec := by
  funext i
  simp only [dimVec_apply, (e.toLinearEquiv i).finrank_eq]

/-- Isomorphic representations have equal total $\mathbb{F}_2$-dimensions. -/
theorem totalDim_eq (e : RepIso V W) : V.totalDim = W.totalDim := by
  simp only [totalDim_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_zmod_space, finrank_zmod_space, (e.toLinearEquiv i).finrank_eq]

/-- Linear equivalence on `RepHom` induced on the right by a `RepIso`. -/
def homEquivRight (e : RepIso V W) (X : SpeciesRep hB₀) :
    RepHom X V ≃ₗ[ZMod 2] RepHom X W :=
  LinearEquiv.ofLinearMap (RepHom.postComp e.toHom) (RepHom.postComp e.invHom)
    (by
      ext f i x
      change (e.toHom.comp (e.invHom.comp f)).apply i x = f.apply i x
      rw [← RepHom.comp_assoc, e.comp_inv, RepHom.id_comp])
    (by
      ext f i x
      change (e.invHom.comp (e.toHom.comp f)).apply i x = f.apply i x
      rw [← RepHom.comp_assoc, e.inv_comp, RepHom.id_comp])

/-- Linear equivalence on `RepHom` induced on the left by a `RepIso`. -/
def homEquivLeft (e : RepIso V W) (X : SpeciesRep hB₀) :
    RepHom W X ≃ₗ[ZMod 2] RepHom V X :=
  LinearEquiv.ofLinearMap (RepHom.preComp e.toHom) (RepHom.preComp e.invHom)
    (by
      ext g i x
      change ((g.comp e.invHom).comp e.toHom).apply i x = g.apply i x
      rw [RepHom.comp_assoc, e.inv_comp, RepHom.comp_id])
    (by
      ext g i x
      change ((g.comp e.toHom).comp e.invHom).apply i x = g.apply i x
      rw [RepHom.comp_assoc, e.comp_inv, RepHom.comp_id])

/-- Linear equivalence on `RepExt1` induced on the right by a `RepIso`. -/
def ext1EquivRight (e : RepIso V W) (X : SpeciesRep hB₀) :
    RepExt1 X V ≃ₗ[ZMod 2] RepExt1 X W :=
  LinearEquiv.ofLinearMap (RepExt1.postComp e.toHom) (RepExt1.postComp e.invHom)
    (by
      ext η
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← RepExt1.postComp_comp, e.comp_inv, RepExt1.postComp_id])
    (by
      ext η
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← RepExt1.postComp_comp, e.inv_comp, RepExt1.postComp_id])

/-- Linear equivalence on `RepExt1` induced on the left by a `RepIso`. -/
def ext1EquivLeft (e : RepIso V W) (X : SpeciesRep hB₀) :
    RepExt1 W X ≃ₗ[ZMod 2] RepExt1 V X :=
  LinearEquiv.ofLinearMap (RepExt1.preComp e.toHom) (RepExt1.preComp e.invHom)
    (by
      ext η
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← RepExt1.preComp_comp, e.inv_comp, RepExt1.preComp_id])
    (by
      ext η
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← RepExt1.preComp_comp, e.comp_inv, RepExt1.preComp_id])

/-- Isomorphic targets yield equal `ZMod 2`-finranks of `RepHom X -`. -/
theorem finrank_hom_eq_right (e : RepIso V W) (X : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (RepHom X V) = Module.finrank (ZMod 2) (RepHom X W) :=
  (e.homEquivRight X).finrank_eq

/-- Isomorphic sources yield equal `ZMod 2`-finranks of `RepHom - X`. -/
theorem finrank_hom_eq_left (e : RepIso V W) (X : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (RepHom V X) = Module.finrank (ZMod 2) (RepHom W X) :=
  (e.homEquivLeft X).finrank_eq.symm

/-- Isomorphic targets yield equal `ZMod 2`-finranks of `RepExt1 X -`. -/
theorem finrank_ext1_eq_right (e : RepIso V W) (X : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (RepExt1 X V) = Module.finrank (ZMod 2) (RepExt1 X W) :=
  (e.ext1EquivRight X).finrank_eq

/-- Isomorphic sources yield equal `ZMod 2`-finranks of `RepExt1 - X`. -/
theorem finrank_ext1_eq_left (e : RepIso V W) (X : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (RepExt1 V X) = Module.finrank (ZMod 2) (RepExt1 W X) :=
  (e.ext1EquivLeft X).finrank_eq.symm

/-- Isomorphic representations have endomorphism algebras of equal `ZMod 2`-finrank. -/
theorem finrank_end_eq (e : RepIso V W) :
    Module.finrank (ZMod 2) (RepHom V V) = Module.finrank (ZMod 2) (RepHom W W) :=
  (e.finrank_hom_eq_right V).trans (e.finrank_hom_eq_left W)

end RepIso

/-! ### Basic Constructions: Zero, Simple, Direct Sum, Finite Products, Subrepresentations -/

/-- The zero species representation. -/
def zeroRep (hB₀ : B₀.IsSkewSymmetrizer d) : SpeciesRep hB₀ where
  space i := Fin 0 → VertexField d i
  act _ _ _ := 0

@[simp]
theorem dimVec_zeroRep : (zeroRep hB₀).dimVec = 0 := by
  funext i
  change (Module.finrank (VertexField d i) (Fin 0 → VertexField d i) : ℤ) = 0
  rw [Module.finrank_pi_fintype]
  simp

@[simp]
theorem totalDim_zeroRep : (zeroRep hB₀).totalDim = 0 := by
  rw [totalDim_eq_zero_iff]
  intro i
  change Subsingleton (Fin 0 → VertexField d i)
  infer_instance

/-- The simple species representation `S_v` supported at vertex `v` with 1-dimensional space
`VertexField d v` and zero arrow maps. -/
def simpleRep (hB₀ : B₀.IsSkewSymmetrizer d) (v : Fin n) : SpeciesRep hB₀ where
  space i := PLift (i = v) → VertexField d i
  act _ _ _ := 0

/-- The dimension vector of `simpleRep hB₀ v` is the standard basis vector `Pi.single v 1`. -/
theorem dimVec_simpleRep (v : Fin n) :
    (simpleRep hB₀ v).dimVec = Pi.single v 1 := by
  funext i
  change (Module.finrank (VertexField d i) (PLift (i = v) → VertexField d i) : ℤ) = _
  rw [Module.finrank_pi_fintype]
  by_cases h : i = v
  · subst h
    have : Unique (PLift (i = i)) := ⟨⟨PLift.up rfl⟩, fun ⟨_⟩ ↦ rfl⟩
    simp
  · have : IsEmpty (PLift (i = v)) := ⟨fun p ↦ h p.down⟩
    simp [Pi.single_eq_of_ne h]

/-- Binary direct sum (biproduct) of two species representations. -/
def prodRep (V W : SpeciesRep hB₀) : SpeciesRep hB₀ where
  space i := V.space i × W.space i
  act i j r :=
    { toFun := fun x p ↦ (V.act i j r x p.1, W.act i j r x p.2)
      map_add_left' := fun x y p ↦ by simp [Prod.mk_add_mk]
      map_add_right' := fun x p q ↦ by simp [Prod.mk_add_mk]
      map_smul_tgt' := fun c x p ↦ by simp [Prod.smul_mk]
      map_smul_src' := fun c x p ↦ by simp [BilinAct.map_smul_src] }

/-- First inclusion `V → V ⊕ W`. -/
def prodInl (V W : SpeciesRep hB₀) : RepHom V (prodRep V W) :=
  RepHom.mk' (fun i ↦ LinearMap.inl (VertexField d i) (V.space i) (W.space i)) fun i j r x v ↦ by
    change (V.act i j r x v, (0 : W.space j)) = (V.act i j r x v, W.act i j r x 0)
    simp

/-- Second inclusion `W → V ⊕ W`. -/
def prodInr (V W : SpeciesRep hB₀) : RepHom W (prodRep V W) :=
  RepHom.mk' (fun i ↦ LinearMap.inr (VertexField d i) (V.space i) (W.space i)) fun i j r x w ↦ by
    change ((0 : V.space j), W.act i j r x w) = (V.act i j r x 0, W.act i j r x w)
    simp

/-- First projection `V ⊕ W → V`. -/
def prodFst (V W : SpeciesRep hB₀) : RepHom (prodRep V W) V :=
  RepHom.mk' (fun i ↦ LinearMap.fst (VertexField d i) (V.space i) (W.space i)) fun _ _ _ _ _ ↦ rfl

/-- Second projection `V ⊕ W → W`. -/
def prodSnd (V W : SpeciesRep hB₀) : RepHom (prodRep V W) W :=
  RepHom.mk' (fun i ↦ LinearMap.snd (VertexField d i) (V.space i) (W.space i)) fun _ _ _ _ _ ↦ rfl

/-- Pairing `U → V ⊕ W`. -/
def prodMk {U V W : SpeciesRep hB₀} (f : RepHom U V) (g : RepHom U W) :
    RepHom U (prodRep V W) :=
  RepHom.mk' (fun i ↦ (f.apply i).prod (g.apply i)) fun i j r x u ↦ by
    change (f.apply j (U.act i j r x u), g.apply j (U.act i j r x u)) =
      (V.act i j r x (f.apply i u), W.act i j r x (g.apply i u))
    rw [f.comm, g.comm]

/-- Copairing `V ⊕ W → X`. -/
def prodCoprod {V W X : SpeciesRep hB₀} (f : RepHom V X) (g : RepHom W X) :
    RepHom (prodRep V W) X :=
  RepHom.mk' (fun i ↦ (f.apply i).coprod (g.apply i)) fun i j r x p ↦ by
    change f.apply j (V.act i j r x p.1) + g.apply j (W.act i j r x p.2) =
      X.act i j r x (f.apply i p.1 + g.apply i p.2)
    rw [f.comm, g.comm, BilinAct.map_add_right]

@[simp]
theorem prodInl_apply (V W : SpeciesRep hB₀) (i : Fin n) (v : V.space i) :
    (prodInl V W).apply i v = (v, (0 : W.space i)) := rfl

@[simp]
theorem prodInr_apply (V W : SpeciesRep hB₀) (i : Fin n) (w : W.space i) :
    (prodInr V W).apply i w = ((0 : V.space i), w) := rfl

@[simp]
theorem prodFst_apply (V W : SpeciesRep hB₀) (i : Fin n) (p : V.space i × W.space i) :
    (prodFst V W).apply i p = p.1 := rfl

@[simp]
theorem prodSnd_apply (V W : SpeciesRep hB₀) (i : Fin n) (p : V.space i × W.space i) :
    (prodSnd V W).apply i p = p.2 := rfl

@[simp]
theorem prodMk_apply {U V W : SpeciesRep hB₀} (f : RepHom U V) (g : RepHom U W)
    (i : Fin n) (u : U.space i) :
    (prodMk f g).apply i u = (f.apply i u, g.apply i u) := rfl

@[simp]
theorem prodCoprod_apply {V W X : SpeciesRep hB₀} (f : RepHom V X) (g : RepHom W X)
    (i : Fin n) (p : V.space i × W.space i) :
    (prodCoprod f g).apply i p = f.apply i p.1 + g.apply i p.2 := rfl

/-- The dimension vector of a binary direct sum is the sum of dimension vectors. -/
theorem dimVec_prodRep (V W : SpeciesRep hB₀) :
    (prodRep V W).dimVec = V.dimVec + W.dimVec := by
  funext i
  change (Module.finrank (VertexField d i) (V.space i × W.space i) : ℤ) = _
  rw [Module.finrank_prod]
  simp [dimVec_apply]

/-- The total $\mathbb{F}_2$-dimension of a binary direct sum is additive. -/
theorem totalDim_prodRep (V W : SpeciesRep hB₀) :
    (prodRep V W).totalDim = V.totalDim + W.totalDim := by
  simp only [totalDim_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_zmod_space, finrank_zmod_space, finrank_zmod_space]
  change (d i).toNat * Module.finrank (VertexField d i) (V.space i × W.space i) = _
  rw [Module.finrank_prod, mul_add]

/-- `Hom(X, V ⊕ W) ≃ Hom(X, V) × Hom(X, W)`. -/
def homProdRight (X V W : SpeciesRep hB₀) :
    RepHom X (prodRep V W) ≃ₗ[ZMod 2] RepHom X V × RepHom X W where
  toFun f := ((prodFst V W).comp f, (prodSnd V W).comp f)
  map_add' f g := by ext i x <;> simp
  map_smul' c f := by ext i x <;> simp
  invFun p := prodMk p.1 p.2
  left_inv f := by ext i x; exact Prod.ext rfl rfl
  right_inv p := by ext i x <;> rfl

/-- `Hom(V ⊕ W, X) ≃ Hom(V, X) × Hom(W, X)`. -/
def homProdLeft (V W X : SpeciesRep hB₀) :
    RepHom (prodRep V W) X ≃ₗ[ZMod 2] RepHom V X × RepHom W X where
  toFun f := (f.comp (prodInl V W), f.comp (prodInr V W))
  map_add' f g := by ext i x <;> rfl
  map_smul' c f := by ext i x <;> rfl
  invFun p := prodCoprod p.1 p.2
  left_inv f := by
    ext i p
    have hsplit : (prodInl V W).apply i p.1 + (prodInr V W).apply i p.2 = p :=
      Prod.ext (add_zero p.1) (zero_add p.2)
    change f.apply i ((prodInl V W).apply i p.1) + f.apply i ((prodInr V W).apply i p.2) =
      f.apply i p
    rw [← map_add, hsplit]
  right_inv p := by
    ext i x
    · change p.1.apply i x + p.2.apply i 0 = p.1.apply i x; simp
    · change p.1.apply i 0 + p.2.apply i x = p.2.apply i x; simp

/-- `Ext1(X, V ⊕ W) ≃ Ext1(X, V) × Ext1(X, W)`. -/
def ext1ProdRight (X V W : SpeciesRep hB₀) :
    RepExt1 X (prodRep V W) ≃ₗ[ZMod 2] RepExt1 X V × RepExt1 X W where
  toFun η := (RepExt1.postComp (prodFst V W) η, RepExt1.postComp (prodSnd V W) η)
  map_add' η₁ η₂ := by ext <;> simp
  map_smul' c η := by ext <;> simp
  invFun p := RepExt1.postComp (prodInl V W) p.1 + RepExt1.postComp (prodInr V W) p.2
  left_inv η := by
    dsimp only
    rw [← RepExt1.postComp_comp, ← RepExt1.postComp_comp, ← RepExt1.postComp_add]
    have hid : (prodInl V W).comp (prodFst V W) + (prodInr V W).comp (prodSnd V W) =
        RepHom.id (prodRep V W) := by
      ext i p
      exact Prod.ext (add_zero p.1) (zero_add p.2)
    rw [hid, RepExt1.postComp_id]
  right_inv p := by
    have h11 : (prodFst V W).comp (prodInl V W) = RepHom.id V := by ext i v; rfl
    have h12 : (prodFst V W).comp (prodInr V W) = 0 := by ext i w; rfl
    have h21 : (prodSnd V W).comp (prodInl V W) = 0 := by ext i v; rfl
    have h22 : (prodSnd V W).comp (prodInr V W) = RepHom.id W := by ext i w; rfl
    ext
    · dsimp only
      rw [map_add, ← RepExt1.postComp_comp, ← RepExt1.postComp_comp, h11, h12,
        RepExt1.postComp_id, RepExt1.postComp_zero, add_zero]
    · dsimp only
      rw [map_add, ← RepExt1.postComp_comp, ← RepExt1.postComp_comp, h21, h22,
        RepExt1.postComp_id, RepExt1.postComp_zero, zero_add]

/-- `Ext1(V ⊕ W, X) ≃ Ext1(V, X) × Ext1(W, X)`. -/
def ext1ProdLeft (V W X : SpeciesRep hB₀) :
    RepExt1 (prodRep V W) X ≃ₗ[ZMod 2] RepExt1 V X × RepExt1 W X where
  toFun η := (RepExt1.preComp (prodInl V W) η, RepExt1.preComp (prodInr V W) η)
  map_add' η₁ η₂ := by ext <;> simp
  map_smul' c η := by ext <;> simp
  invFun p := RepExt1.preComp (prodFst V W) p.1 + RepExt1.preComp (prodSnd V W) p.2
  left_inv η := by
    dsimp only
    rw [← RepExt1.preComp_comp, ← RepExt1.preComp_comp, ← RepExt1.preComp_add]
    have hid : (prodInl V W).comp (prodFst V W) + (prodInr V W).comp (prodSnd V W) =
        RepHom.id (prodRep V W) := by
      ext i p
      exact Prod.ext (add_zero p.1) (zero_add p.2)
    rw [hid, RepExt1.preComp_id]
  right_inv p := by
    have h11 : (prodFst V W).comp (prodInl V W) = RepHom.id V := by ext i v; rfl
    have h12 : (prodFst V W).comp (prodInr V W) = 0 := by ext i w; rfl
    have h21 : (prodSnd V W).comp (prodInl V W) = 0 := by ext i v; rfl
    have h22 : (prodSnd V W).comp (prodInr V W) = RepHom.id W := by ext i w; rfl
    ext
    · dsimp only
      rw [map_add, ← RepExt1.preComp_comp, ← RepExt1.preComp_comp, h11, h21,
        RepExt1.preComp_id, RepExt1.preComp_zero, add_zero]
    · dsimp only
      rw [map_add, ← RepExt1.preComp_comp, ← RepExt1.preComp_comp, h12, h22,
        RepExt1.preComp_id, RepExt1.preComp_zero, zero_add]

/-- Finite direct sum `⨁_{t : ι} F t` of species representations. -/
def piRep {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) : SpeciesRep hB₀ where
  space i := ∀ t : ι, (F t).space i
  act i j r :=
    { toFun := fun x v t ↦ (F t).act i j r x (v t)
      map_add_left' := fun x y v ↦ by funext t; simp
      map_add_right' := fun x v w ↦ by funext t; simp
      map_smul_tgt' := fun c x v ↦ by funext t; simp
      map_smul_src' := fun c x v ↦ by funext t; simp [BilinAct.map_smul_src] }

/-- Projection `(⨁ F) → F t`. -/
def piProj {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) (t : ι) :
    RepHom (piRep F) (F t) :=
  RepHom.mk' (fun _ ↦ LinearMap.proj t) fun _ _ _ _ _ ↦ rfl

/-- Inclusion `F t → (⨁ F)`. -/
def piIncl {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → SpeciesRep hB₀) (t : ι) :
    RepHom (F t) (piRep F) :=
  RepHom.mk' (fun i ↦ LinearMap.single (VertexField d i) (fun s ↦ (F s).space i) t)
    fun i j r x v ↦ by
      funext s
      change Pi.single (M := fun q ↦ (F q).space j) t ((F t).act i j r x v) s =
        (F s).act i j r x (Pi.single (M := fun q ↦ (F q).space i) t v s)
      by_cases h : s = t
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]

/-- Universal map into a finite product `U → ⨁ F`. -/
def piMk {ι : Type} [Fintype ι] {U : SpeciesRep hB₀} {F : ι → SpeciesRep hB₀}
    (f : ∀ t : ι, RepHom U (F t)) : RepHom U (piRep F) :=
  RepHom.mk' (fun i ↦ LinearMap.pi (fun t ↦ (f t).apply i)) fun i j r x u ↦ by
    funext t
    exact (f t).comm i j r x u

/-- Universal map out of a finite direct sum `(⨁ F) → X`. -/
def piCoprod {ι : Type} [Fintype ι] {F : ι → SpeciesRep hB₀} {X : SpeciesRep hB₀}
    (f : ∀ t : ι, RepHom (F t) X) : RepHom (piRep F) X :=
  RepHom.mk' (fun i ↦ ∑ t : ι, ((f t).apply i).comp (LinearMap.proj (R := VertexField d i) t))
    fun i j r x v ↦ by
      rw [LinearMap.sum_apply, LinearMap.sum_apply, BilinAct.map_sum_right]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (f t).comm i j r x (v t)

@[simp]
theorem piProj_apply {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) (t : ι)
    (i : Fin n) (v : ∀ s : ι, (F s).space i) :
    (piProj F t).apply i v = v t := rfl

@[simp]
theorem piIncl_apply {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → SpeciesRep hB₀) (t : ι)
    (i : Fin n) (v : (F t).space i) :
    (piIncl F t).apply i v = Pi.single (M := fun s ↦ (F s).space i) t v := rfl

@[simp]
theorem piMk_apply {ι : Type} [Fintype ι] {U : SpeciesRep hB₀} {F : ι → SpeciesRep hB₀}
    (f : ∀ t : ι, RepHom U (F t)) (i : Fin n) (u : U.space i) (t : ι) :
    (piMk f).apply i u t = (f t).apply i u := rfl

@[simp]
theorem piCoprod_apply {ι : Type} [Fintype ι] {F : ι → SpeciesRep hB₀} {X : SpeciesRep hB₀}
    (f : ∀ t : ι, RepHom (F t) X) (i : Fin n) (v : (piRep F).space i) :
    (piCoprod f).apply i v = ∑ t : ι, (f t).apply i (v t) := by
  exact LinearMap.sum_apply Finset.univ
    (fun t : ι ↦ ((f t).apply i).comp (LinearMap.proj (R := VertexField d i) t))
    (v : ∀ t : ι, (F t).space i)

/-- Composing the `t`-th projection with the `t`-th inclusion is the identity on `F t`. -/
theorem piProj_comp_piIncl_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → SpeciesRep hB₀) (t : ι) :
    (piProj F t).comp (piIncl F t) = RepHom.id (F t) := by
  ext i v
  change Pi.single (M := fun s ↦ (F s).space i) t v t = v
  simp

/-- Composing the `s`-th projection with the `t`-th inclusion vanishes for `s ≠ t`. -/
theorem piProj_comp_piIncl_ne {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → SpeciesRep hB₀) {s t : ι} (h : s ≠ t) :
    (piProj F s).comp (piIncl F t) = 0 := by
  ext i v
  change Pi.single (M := fun q ↦ (F q).space i) t v s = 0
  exact Pi.single_eq_of_ne (M := fun q ↦ (F q).space i) h v

/-- Resolution of `RepHom.id (piRep F)` into coordinate idempotents `piIncl F t ∘ piProj F t`. -/
theorem sum_piIncl_comp_piProj {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → SpeciesRep hB₀) :
    ∑ t : ι, (piIncl F t).comp (piProj F t) = RepHom.id (piRep F) := by
  ext i v
  rw [RepHom.apply_sum]
  funext s
  change (∑ t : ι, Pi.single (M := fun r ↦ (F r).space i) t (v t)) s = v s
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    exact Pi.single_eq_of_ne (M := fun r ↦ (F r).space i) (Ne.symm hts) (v t)
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- The dimension vector of a finite direct sum is the sum of its summands' dimension vectors. -/
theorem dimVec_piRep {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) :
    (piRep F).dimVec = ∑ t : ι, (F t).dimVec := by
  funext i
  change (Module.finrank (VertexField d i) (∀ t : ι, (F t).space i) : ℤ) = _
  rw [Module.finrank_pi_fintype]
  simp [dimVec_apply]

/-- The total $\mathbb{F}_2$-dimension of a finite direct sum is the sum of its summands'
total dimensions. -/
theorem totalDim_piRep {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) :
    (piRep F).totalDim = ∑ t : ι, (F t).totalDim := by
  simp only [totalDim_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_zmod_space]
  change (d i).toNat * Module.finrank (VertexField d i) (∀ t : ι, (F t).space i) = _
  rw [Module.finrank_pi_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ (finrank_zmod_space (F t) i).symm

/-- `Hom(X, ⨁ F) ≃ ∀ t, Hom(X, F t)`. -/
def homPiRight {ι : Type} [Fintype ι] (X : SpeciesRep hB₀) (F : ι → SpeciesRep hB₀) :
    RepHom X (piRep F) ≃ₗ[ZMod 2] ∀ t : ι, RepHom X (F t) where
  toFun f t := (piProj F t).comp f
  map_add' f g := by funext t; ext i x; rfl
  map_smul' c f := by funext t; ext i x; rfl
  invFun g := piMk g
  left_inv f := by ext i x; funext t; rfl
  right_inv g := by funext t; ext i x; rfl

/-- `Hom(⨁ F, X) ≃ ∀ t, Hom(F t, X)`. -/
def homPiLeft {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → SpeciesRep hB₀)
    (X : SpeciesRep hB₀) :
    RepHom (piRep F) X ≃ₗ[ZMod 2] ∀ t : ι, RepHom (F t) X where
  toFun f t := f.comp (piIncl F t)
  map_add' f g := by funext t; ext i x; rfl
  map_smul' c f := by funext t; ext i x; rfl
  invFun g := piCoprod g
  left_inv f := by
    have hsum : f = f.comp (∑ t : ι, (piIncl F t).comp (piProj F t)) := by
      rw [sum_piIncl_comp_piProj, RepHom.comp_id]
    ext i v
    dsimp only
    conv_rhs => rw [hsum]
    rw [piCoprod_apply, RepHom.comp_apply, RepHom.apply_sum, map_sum]
    rfl
  right_inv g := by
    funext t
    ext i v
    dsimp only
    rw [RepHom.comp_apply, piCoprod_apply]
    change (∑ s : ι, (g s).apply i (Pi.single (M := fun q ↦ (F q).space i) t v s)) = (g t).apply i v
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      rw [Pi.single_eq_of_ne (M := fun q ↦ (F q).space i) hst, map_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht

/-- `Ext1(X, ⨁ F) ≃ ∀ t, Ext1(X, F t)`. -/
def ext1PiRight {ι : Type} [Fintype ι] [DecidableEq ι] (X : SpeciesRep hB₀)
    (F : ι → SpeciesRep hB₀) :
    RepExt1 X (piRep F) ≃ₗ[ZMod 2] ∀ t : ι, RepExt1 X (F t) where
  toFun η t := RepExt1.postComp (piProj F t) η
  map_add' η₁ η₂ := by funext t; simp
  map_smul' c η := by funext t; simp
  invFun g := ∑ t : ι, RepExt1.postComp (piIncl F t) (g t)
  left_inv η := by
    have h : ∀ s : Finset ι,
        ∑ t ∈ s, RepExt1.postComp (piIncl F t) (RepExt1.postComp (piProj F t) η) =
          RepExt1.postComp (∑ t ∈ s, (piIncl F t).comp (piProj F t)) η := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← RepExt1.postComp_comp,
          RepExt1.postComp_add]
    exact (h Finset.univ).trans (by rw [sum_piIncl_comp_piProj, RepExt1.postComp_id])
  right_inv g := by
    funext s
    change RepExt1.postComp (piProj F s) (∑ t : ι, RepExt1.postComp (piIncl F t) (g t)) = g s
    rw [map_sum, Finset.sum_eq_single s]
    · rw [← RepExt1.postComp_comp, piProj_comp_piIncl_self, RepExt1.postComp_id]
    · intro t _ hts
      rw [← RepExt1.postComp_comp, piProj_comp_piIncl_ne F (Ne.symm hts), RepExt1.postComp_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs

/-- `Ext1(⨁ F, X) ≃ ∀ t, Ext1(F t, X)`. -/
def ext1PiLeft {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → SpeciesRep hB₀)
    (X : SpeciesRep hB₀) :
    RepExt1 (piRep F) X ≃ₗ[ZMod 2] ∀ t : ι, RepExt1 (F t) X where
  toFun η t := RepExt1.preComp (piIncl F t) η
  map_add' η₁ η₂ := by funext t; simp
  map_smul' c η := by funext t; simp
  invFun g := ∑ t : ι, RepExt1.preComp (piProj F t) (g t)
  left_inv η := by
    have h : ∀ s : Finset ι,
        ∑ t ∈ s, RepExt1.preComp (piProj F t) (RepExt1.preComp (piIncl F t) η) =
          RepExt1.preComp (∑ t ∈ s, (piIncl F t).comp (piProj F t)) η := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← RepExt1.preComp_comp,
          RepExt1.preComp_add]
    exact (h Finset.univ).trans (by rw [sum_piIncl_comp_piProj, RepExt1.preComp_id])
  right_inv g := by
    funext s
    change RepExt1.preComp (piIncl F s) (∑ t : ι, RepExt1.preComp (piProj F t) (g t)) = g s
    rw [map_sum, Finset.sum_eq_single s]
    · rw [← RepExt1.preComp_comp, piProj_comp_piIncl_self, RepExt1.preComp_id]
    · intro t _ hts
      rw [← RepExt1.preComp_comp, piProj_comp_piIncl_ne F hts, RepExt1.preComp_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Finite power $V^{\oplus m}$. -/
abbrev powRep (V : SpeciesRep hB₀) (m : ℕ) : SpeciesRep hB₀ :=
  piRep (fun _ : Fin m ↦ V)

/-! ### Subrepresentations, Quotients, Kernels, Images, Traces, and Short Exact Sequences -/

/-- A subrepresentation of a species representation `V`. -/
structure Subrep (V : SpeciesRep hB₀) where
  /-- Subspace at each vertex `i`. -/
  sub : ∀ i : Fin n, Submodule (VertexField d i) (V.space i)
  /-- Closure under all arrow bimodule actions. -/
  closed : ∀ i j r x v, v ∈ sub i → V.act i j r x v ∈ sub j

namespace Subrep

variable {V W : SpeciesRep hB₀}

@[ext]
theorem ext {S T : Subrep V} (h : ∀ i, S.sub i = T.sub i) : S = T := by
  cases S; cases T; congr; funext i; exact h i

/-- A subrepresentation viewed as a standalone `SpeciesRep`. -/
def toRep (S : Subrep V) : SpeciesRep hB₀ where
  space i := ↥(S.sub i)
  act i j r :=
    { toFun := fun x v ↦ ⟨V.act i j r x v.1, S.closed i j r x v.1 v.2⟩
      map_add_left' := fun _ _ _ ↦ Subtype.ext (BilinAct.map_add_left _ _ _ _)
      map_add_right' := fun _ _ _ ↦ Subtype.ext (BilinAct.map_add_right _ _ _ _)
      map_smul_tgt' := fun _ _ _ ↦ Subtype.ext (BilinAct.map_smul_tgt _ _ _ _)
      map_smul_src' := fun _ _ _ ↦ Subtype.ext (BilinAct.map_smul_src _ _ _ _) }

/-- Canonical inclusion `S.toRep → V`. -/
def incl (S : Subrep V) : RepHom S.toRep V :=
  RepHom.mk' (fun i ↦ (S.sub i).subtype) fun _ _ _ _ _ ↦ rfl

@[simp]
theorem incl_apply (S : Subrep V) (i : Fin n) (v : ↥(S.sub i)) :
    S.incl.apply i v = v.1 := rfl

/-- The canonical inclusion `S.incl` of a subrepresentation is a monomorphism. -/
theorem incl_isMono (S : Subrep V) : S.incl.IsMono :=
  fun _ _ _ h ↦ Subtype.ext h

/-- Quotient representation `V / S`. -/
def quotRep (S : Subrep V) : SpeciesRep hB₀ where
  space i := V.space i ⧸ S.sub i
  act i j r :=
    { toFun := fun x ↦
        QuotientAddGroup.lift (S.sub i).toAddSubgroup
          ((S.sub j).mkQ.toAddMonoidHom.comp
            { toFun := V.act i j r x
              map_zero' := BilinAct.map_zero_right _ _
              map_add' := BilinAct.map_add_right _ _ })
          (fun v hv ↦ by
            change Submodule.Quotient.mk (V.act i j r x v) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact S.closed i j r x v hv)
      map_add_left' := fun x y q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk (V.act i j r (x + y) v) =
            Submodule.Quotient.mk (V.act i j r x v) + Submodule.Quotient.mk (V.act i j r y v)
          rw [BilinAct.map_add_left, Submodule.Quotient.mk_add]
      map_add_right' := fun x q₁ q₂ ↦ map_add _ q₁ q₂
      map_smul_tgt' := fun c x q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk (V.act i j r (edgeEmbTgt hB₀ i j c * x) v) =
            c • Submodule.Quotient.mk (V.act i j r x v)
          rw [BilinAct.map_smul_tgt, Submodule.Quotient.mk_smul]
      map_smul_src' := fun c x q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk (V.act i j r (x * edgeEmbSrc hB₀ i j c) v) =
            Submodule.Quotient.mk (V.act i j r x (c • v))
          rw [BilinAct.map_smul_src] }

/-- Quotient projection `V → V / S`. -/
def quotMk (S : Subrep V) : RepHom V S.quotRep :=
  RepHom.mk' (fun i ↦ (S.sub i).mkQ) fun _ _ _ _ _ ↦ rfl

@[simp]
theorem quotMk_apply (S : Subrep V) (i : Fin n) (v : V.space i) :
    S.quotMk.apply i v = Submodule.Quotient.mk v := rfl

/-- The canonical quotient map `S.quotMk` is an epimorphism. -/
theorem quotMk_isEpi (S : Subrep V) : S.quotMk.IsEpi :=
  fun i ↦ Submodule.mkQ_surjective (S.sub i)

/-- Universal factorization of a morphism `f : V → W` vanishing on `S` through `V / S`. -/
def liftQ (S : Subrep V) (f : RepHom V W) (hf : ∀ i, S.sub i ≤ LinearMap.ker (f.apply i)) :
    RepHom S.quotRep W :=
  RepHom.mk' (fun i ↦ (S.sub i).liftQ (f.apply i) (hf i)) fun i j r x q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact f.comm i j r x v

@[simp]
theorem liftQ_comp_quotMk (S : Subrep V) (f : RepHom V W)
    (hf : ∀ i, S.sub i ≤ LinearMap.ker (f.apply i)) :
    (S.liftQ f hf).comp S.quotMk = f := by
  ext i v; rfl

/-- Dimension vectors add across a subrepresentation and its quotient. -/
theorem dimVec_add_quot (S : Subrep V) :
    S.toRep.dimVec + S.quotRep.dimVec = V.dimVec := by
  funext i
  change (Module.finrank (VertexField d i) ↥(S.sub i) : ℤ) +
      (Module.finrank (VertexField d i) (V.space i ⧸ S.sub i) : ℤ) =
    (Module.finrank (VertexField d i) (V.space i) : ℤ)
  have h := Submodule.finrank_quotient_add_finrank (S.sub i)
  omega

/-- Total $\mathbb{F}_2$-dimensions add across a subrepresentation and its quotient. -/
theorem totalDim_add_quot (S : Subrep V) :
    S.toRep.totalDim + S.quotRep.totalDim = V.totalDim := by
  simp only [totalDim_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_zmod_space, finrank_zmod_space, finrank_zmod_space, ← mul_add]
  have h := Submodule.finrank_quotient_add_finrank (S.sub i)
  change (d i).toNat * (Module.finrank (VertexField d i) ↥(S.sub i) +
      Module.finrank (VertexField d i) (V.space i ⧸ S.sub i)) =
    (d i).toNat * Module.finrank (VertexField d i) (V.space i)
  rw [add_comm, h]

/-- A subrepresentation has total $\mathbb{F}_2$-dimension at most that of the ambient
representation. -/
theorem totalDim_le (S : Subrep V) : S.toRep.totalDim ≤ V.totalDim := by
  have := S.totalDim_add_quot; omega

/-- Bottom (zero) subrepresentation. -/
def bot (V : SpeciesRep hB₀) : Subrep V where
  sub _ := ⊥
  closed i j r x v hv := by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, BilinAct.map_zero_right]

/-- Top (whole) subrepresentation. -/
def top (V : SpeciesRep hB₀) : Subrep V where
  sub _ := ⊤
  closed _ _ _ _ _ _ := trivial

/-- Supremum (sum) of two subrepresentations. -/
def sup (S T : Subrep V) : Subrep V where
  sub i := S.sub i ⊔ T.sub i
  closed i j r x v hv := by
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    rw [BilinAct.map_add_right]
    exact Submodule.add_mem_sup (S.closed i j r x a ha) (T.closed i j r x b hb)

/-- Infimum (intersection) of two subrepresentations. -/
def inf (S T : Subrep V) : Subrep V where
  sub i := S.sub i ⊓ T.sub i
  closed i j r x v hv := ⟨S.closed i j r x v hv.1, T.closed i j r x v hv.2⟩

/-- Kernel subrepresentation of a morphism `f : V → W`. -/
def ker (f : RepHom V W) : Subrep V where
  sub i := LinearMap.ker (f.apply i)
  closed i j r x v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [f.comm, hv, BilinAct.map_zero_right]

/-- Image subrepresentation of a morphism `f : V → W`. -/
def im (f : RepHom V W) : Subrep W where
  sub i := LinearMap.range (f.apply i)
  closed i j r x w hw := by
    rcases hw with ⟨v, rfl⟩
    exact ⟨V.act i j r x v, f.comm i j r x v⟩

/-- Trace of `U` in `V`: the subrepresentation spanned by the images of all `f : RepHom U V`. -/
def trace (U V : SpeciesRep hB₀) : Subrep V where
  sub i := ⨆ f : RepHom U V, LinearMap.range (f.apply i)
  closed i j r x v hv := by
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv with ⟨c, hc, rfl⟩
    rw [Finsupp.sum, BilinAct.map_sum_right]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rcases hc f with ⟨u, hu⟩
    rw [← hu]
    exact Submodule.mem_iSup_of_mem f ⟨U.act i j r x u, f.comm i j r x u⟩

/-- Corestriction of a morphism `f : V → W` to its image subrepresentation. -/
def toIm (f : RepHom V W) : RepHom V (im f).toRep :=
  RepHom.mk' (fun i ↦ (f.apply i).rangeRestrict) fun i j r x v ↦ Subtype.ext (f.comm i j r x v)

/-- Corestriction of a morphism to its image subrepresentation is an epimorphism. -/
theorem toIm_isEpi (f : RepHom V W) : (toIm f).IsEpi :=
  fun i w ↦ by
    rcases w.2 with ⟨v, hv⟩
    exact ⟨v, Subtype.ext hv⟩

/-- Composing the image inclusion with `toIm f` recovers `f`. -/
theorem incl_comp_toIm (f : RepHom V W) : (im f).incl.comp (toIm f) = f := by
  ext i v; rfl

end Subrep

/-- A short exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$
of species representations. -/
structure ShortExact {A B C : SpeciesRep hB₀} (f : RepHom A B) (g : RepHom B C) : Prop where
  /-- `f` is componentwise injective. -/
  mono : f.IsMono
  /-- `g` is componentwise surjective. -/
  epi : g.IsEpi
  /-- Exactness at the middle term at every vertex `i`. -/
  exact : ∀ i : Fin n, LinearMap.range (f.apply i) = LinearMap.ker (g.apply i)

namespace ShortExact

variable {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}

/-- In a short exact sequence `0 → A → B → C → 0`, the composite `g ∘ f` vanishes. -/
theorem comp_eq_zero (h : ShortExact f g) : g.comp f = 0 := by
  ext i a
  have ha : f.apply i a ∈ LinearMap.ker (g.apply i) := by
    rw [← h.exact i]; exact ⟨a, rfl⟩
  exact ha

/-- Canonical short exact sequence `0 → S → B → B / S → 0` of a subrepresentation. -/
theorem ofSubrep (S : Subrep B) : ShortExact S.incl S.quotMk where
  mono := S.incl_isMono
  epi := S.quotMk_isEpi
  exact i := by
    change LinearMap.range (S.sub i).subtype = LinearMap.ker (S.sub i).mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]

/-- Canonical short exact sequence `0 → ker g → B → C → 0` of an epimorphism `g`. -/
theorem ofKer (g : RepHom B C) (hg : g.IsEpi) : ShortExact (Subrep.ker g).incl g where
  mono := (Subrep.ker g).incl_isMono
  epi := hg
  exact i := by
    change LinearMap.range (LinearMap.ker (g.apply i)).subtype = LinearMap.ker (g.apply i)
    exact Submodule.range_subtype _

/-- Split short exact sequence `0 → V → V ⊕ W → W → 0` of a binary direct sum. -/
theorem ofProd (V W : SpeciesRep hB₀) : ShortExact (prodInl V W) (prodSnd V W) where
  mono i v₁ v₂ h := by
    have h1 : (v₁, (0 : W.space i)) = (v₂, (0 : W.space i)) := h
    exact (Prod.mk.inj h1).1
  epi i w := ⟨(0, w), rfl⟩
  exact i := by
    ext ⟨v, w⟩
    change (∃ x, (x, (0 : W.space i)) = (v, w)) ↔ w = 0
    constructor
    · rintro ⟨x, h⟩; exact (Prod.mk.inj h).2.symm
    · intro hw; exact ⟨v, Prod.ext rfl hw.symm⟩

/-- Dimension vectors are additive along a short exact sequence. -/
theorem dimVec_eq (h : ShortExact f g) : B.dimVec = A.dimVec + C.dimVec := by
  funext i
  simp only [Pi.add_apply, dimVec_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker (g.apply i)
  have hrg : Module.finrank (VertexField d i) (LinearMap.range (g.apply i)) =
      Module.finrank (VertexField d i) (C.space i) := by
    rw [LinearMap.range_eq_top.mpr (h.epi i), finrank_top]
  have hker : Module.finrank (VertexField d i) (LinearMap.ker (g.apply i)) =
      Module.finrank (VertexField d i) (A.space i) := by
    rw [← h.exact i, LinearMap.finrank_range_of_inj (h.mono i)]
  omega

/-- Total $\mathbb{F}_2$-dimension is additive along a short exact sequence. -/
theorem totalDim_eq (h : ShortExact f g) : B.totalDim = A.totalDim + C.totalDim := by
  simp only [totalDim_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := congr_fun h.dimVec_eq i
  simp only [Pi.add_apply, dimVec_apply] at hd
  rw [finrank_zmod_space, finrank_zmod_space, finrank_zmod_space, ← mul_add]
  congr 1
  omega

end ShortExact

end SpeciesRep

end TauCeti
