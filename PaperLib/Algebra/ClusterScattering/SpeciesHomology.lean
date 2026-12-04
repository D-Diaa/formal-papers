module

public import PaperLib.Algebra.ClusterScattering.SpeciesCategory

/-!
# Species Homology: Six-Term `Hom`/`Ext1` Exact Sequences, Heredity, and Universal Extensions

This module constructs vertex-wise linear splittings of short exact sequences of species
representations, concrete extensions `extRep ξ`, the canonical Yoneda class `ShortExact.extClass`,
the covariant and contravariant six-term `Hom`/`Ext1` exact sequences (including heredity:
surjectivity of `Ext1` pushforwards and pullbacks), splitting criteria, and right/minimal-left
universal extensions.

## Main declarations

- `TauCeti.SpeciesRep.extRep`, `TauCeti.SpeciesRep.extRepInl`, `TauCeti.SpeciesRep.extRepSnd`,
  `TauCeti.SpeciesRep.shortExact_extRep`: concrete extension representations $E_\xi$ built from
  1-cochains and their canonical short exact sequences.
- `TauCeti.SpeciesRep.LinearSplit`, `TauCeti.SpeciesRep.ShortExact.linearSplit`,
  `TauCeti.SpeciesRep.LinearSplit.ofExtRep`, `TauCeti.SpeciesRep.LinearSplit.cocycle`,
  `TauCeti.SpeciesRep.LinearSplit.isoExtRep`, `TauCeti.SpeciesRep.LinearSplit.mk_cocycle_eq`:
  vertex-wise linear splittings, associated 1-cocycles, and splitting independence.
- `TauCeti.SpeciesRep.ShortExact.extClass`, `TauCeti.SpeciesRep.ShortExact.connCov`,
  `TauCeti.SpeciesRep.ShortExact.connContra`: Yoneda extension classes and covariant/contravariant
  connecting homomorphisms.
- `TauCeti.SpeciesRep.ShortExact.postComp_hom_injective`,
  `TauCeti.SpeciesRep.ShortExact.range_postComp_hom_eq_ker`,
  `TauCeti.SpeciesRep.ShortExact.range_postComp_hom_eq_ker_connCov`,
  `TauCeti.SpeciesRep.ShortExact.range_connCov_eq_ker_postComp`,
  `TauCeti.SpeciesRep.ShortExact.range_postComp_ext1_eq_ker`,
  `TauCeti.SpeciesRep.ShortExact.postComp_ext1_surjective`,
  `TauCeti.SpeciesRep.ShortExact.preComp_hom_injective`,
  `TauCeti.SpeciesRep.ShortExact.range_preComp_hom_eq_ker`,
  `TauCeti.SpeciesRep.ShortExact.range_preComp_hom_eq_ker_connContra`,
  `TauCeti.SpeciesRep.ShortExact.range_connContra_eq_ker_preComp`,
  `TauCeti.SpeciesRep.ShortExact.range_preComp_ext1_eq_ker`,
  `TauCeti.SpeciesRep.ShortExact.preComp_ext1_surjective`: covariant and contravariant six-term
  `Hom`/`Ext1` exact sequences and heredity.
- `TauCeti.SpeciesRep.ShortExact.splits_right_iff_extClass_eq_zero`,
  `TauCeti.SpeciesRep.ShortExact.splits_left_iff_extClass_eq_zero`,
  `TauCeti.SpeciesRep.ShortExact.isoProdOfSplitsRight`,
  `TauCeti.SpeciesRep.exists_univExt_right`, `TauCeti.SpeciesRep.exists_minUnivExt_left`:
  splitting criteria, right universal extensions, and minimal left universal extensions.
- `TauCeti.SpeciesRep.exists_nontrivial_linearSplit_split_and_nonsplit`: nontrivial rank-$2$
  type-$A_2$ witness exhibiting both split and non-split short exact sequences with `LinearSplit`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### Characteristic-2 Negation Helper -/

/-- In any `ZMod 2`-module, every element satisfies `x + x = 0`. -/
theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • x := by rw [h2]
    _ = 0 := zero_smul _ _

/-- In any `ZMod 2`-module, negation is the identity (`-x = x`). -/
theorem neg_eq_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  neg_eq_of_add_eq_zero_right (add_self_zmod2 x)

private theorem sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_zmod2]

/-! ### Concrete Extensions `extRep` -/

section ConcreteExt

variable {V W : SpeciesRep hB₀}

/-- Concrete extension representation $E_\xi$ built from a 1-cochain `ξ : Cochain1 V W`,
with underlying spaces $W_i \times V_i$ and upper-triangular actions. -/
def extRep (ξ : Cochain1 V W) : SpeciesRep hB₀ where
  space i := W.space i × V.space i
  act i j r :=
    { toFun := fun x p ↦ (W.act i j r x p.1 + ξ i j r x p.2, V.act i j r x p.2)
      map_add_left' := fun x y p ↦ Prod.ext
        (by simp only [Prod.fst_add, BilinAct.map_add_left]; abel)
        (BilinAct.map_add_left _ _ _ _)
      map_add_right' := fun x p q ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, BilinAct.map_add_right]; abel)
        (BilinAct.map_add_right _ _ _ _)
      map_smul_tgt' := fun c x p ↦ Prod.ext
        (by simp only [Prod.smul_fst, BilinAct.map_smul_tgt, smul_add])
        (BilinAct.map_smul_tgt _ _ _ _)
      map_smul_src' := fun c x p ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, BilinAct.map_smul_src])
        (BilinAct.map_smul_src _ _ _ _) }

/-- Canonical inclusion `W → extRep ξ`. -/
def extRepInl (ξ : Cochain1 V W) : RepHom W (extRep ξ) :=
  RepHom.mk' (fun i ↦ LinearMap.inl (VertexField d i) (W.space i) (V.space i)) fun i j r x w ↦ by
    change (W.act i j r x w, (0 : V.space j)) =
      (W.act i j r x w + ξ i j r x 0, V.act i j r x 0)
    simp

/-- Canonical projection `extRep ξ → V`. -/
def extRepSnd (ξ : Cochain1 V W) : RepHom (extRep ξ) V :=
  RepHom.mk' (fun i ↦ LinearMap.snd (VertexField d i) (W.space i) (V.space i)) fun _ _ _ _ _ ↦ rfl

@[simp]
theorem extRepInl_apply (ξ : Cochain1 V W) (i : Fin n) (w : W.space i) :
    (extRepInl ξ).apply i w = (w, (0 : V.space i)) := rfl

@[simp]
theorem extRepSnd_apply (ξ : Cochain1 V W) (i : Fin n) (p : W.space i × V.space i) :
    (extRepSnd ξ).apply i p = p.2 := rfl

/-- The canonical sequence `0 → W → extRep ξ → V → 0` is short exact. -/
theorem shortExact_extRep (ξ : Cochain1 V W) : ShortExact (extRepInl ξ) (extRepSnd ξ) where
  mono i w₁ w₂ h := by
    have h1 : (w₁, (0 : V.space i)) = (w₂, (0 : V.space i)) := h
    exact (Prod.mk.inj h1).1
  epi i v := ⟨(0, v), rfl⟩
  exact i := by
    ext ⟨w, v⟩
    change (∃ x, (x, (0 : V.space i)) = (w, v)) ↔ v = 0
    constructor
    · rintro ⟨x, h⟩; exact (Prod.mk.inj h).2.symm
    · intro hv; exact ⟨w, Prod.ext rfl hv.symm⟩

end ConcreteExt

/-! ### Vertex-Wise Linear Splittings and Yoneda Extension Classes -/

/-- A vertex-wise `VertexField`-linear splitting of a short exact sequence
$0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$. -/
structure LinearSplit {A B C : SpeciesRep hB₀} (f : RepHom A B) (g : RepHom B C) where
  /-- Linear section `C_i → B_i`. -/
  sec : ∀ i : Fin n, C.space i →ₗ[VertexField d i] B.space i
  /-- Linear retraction `B_i → A_i`. -/
  ret : ∀ i : Fin n, B.space i →ₗ[VertexField d i] A.space i
  /-- `g_i ∘ sec_i = id`. -/
  g_sec : ∀ i c, g.apply i (sec i c) = c
  /-- `ret_i ∘ f_i = id`. -/
  ret_f : ∀ i a, ret i (f.apply i a) = a
  /-- `ret_i ∘ sec_i = 0`. -/
  ret_sec : ∀ i c, ret i (sec i c) = 0
  /-- Direct-sum decomposition `f_i (ret_i b) + sec_i (g_i b) = b`. -/
  decomp : ∀ i b, f.apply i (ret i b) + sec i (g.apply i b) = b

namespace ShortExact

variable {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}

/-- Every short exact sequence of finite-dimensional species representations admits a vertex-wise
linear splitting. -/
def linearSplit (hse : ShortExact f g) : LinearSplit f g := by
  let s : ∀ i, C.space i →ₗ[VertexField d i] B.space i := fun i ↦
    (LinearMap.exists_rightInverse_of_surjective (g.apply i)
      (LinearMap.range_eq_top.mpr (hse.epi i))).choose
  have hs : ∀ i, (g.apply i).comp (s i) = LinearMap.id := fun i ↦
    (LinearMap.exists_rightInverse_of_surjective (g.apply i)
      (LinearMap.range_eq_top.mpr (hse.epi i))).choose_spec
  have hgs : ∀ i c, g.apply i (s i c) = c := fun i c ↦
    congr_arg (fun φ : C.space i →ₗ[VertexField d i] C.space i ↦ φ c) (hs i)
  let e : ∀ i, A.space i ≃ₗ[VertexField d i] LinearMap.range (f.apply i) :=
    fun i ↦ LinearEquiv.ofInjective (f.apply i) (hse.mono i)
  let proj : ∀ i, B.space i →ₗ[VertexField d i] LinearMap.range (f.apply i) := fun i ↦
    { toFun := fun b ↦ ⟨b - s i (g.apply i b), by
        rw [hse.exact i, LinearMap.mem_ker, map_sub, hgs, sub_self]⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by
        change b₁ + b₂ - s i (g.apply i (b₁ + b₂)) =
          (b₁ - s i (g.apply i b₁)) + (b₂ - s i (g.apply i b₂))
        simp only [map_add]; abel)
      map_smul' := fun c b ↦ Subtype.ext (by
        change c • b - s i (g.apply i (c • b)) = c • (b - s i (g.apply i b))
        simp only [map_smul, smul_sub]) }
  let r : ∀ i, B.space i →ₗ[VertexField d i] A.space i :=
    fun i ↦ (e i).symm.toLinearMap.comp (proj i)
  have hdecomp : ∀ i b, f.apply i (r i b) + s i (g.apply i b) = b := fun i b ↦ by
    have hfr : f.apply i (r i b) = (e i (r i b)).1 := rfl
    have heq : e i (r i b) = proj i b := (e i).apply_symm_apply (proj i b)
    rw [hfr, heq]
    exact sub_add_cancel b (s i (g.apply i b))
  refine ⟨s, r, hgs, ?_, ?_, hdecomp⟩
  · intro i a
    apply hse.mono i
    have hgf : g.apply i (f.apply i a) = 0 := by
      have := hse.comp_eq_zero
      exact congr_arg (fun φ : RepHom A C ↦ φ.apply i a) this
    have hd := hdecomp i (f.apply i a)
    rw [hgf, map_zero, add_zero] at hd
    exact hd
  · intro i c
    apply hse.mono i
    have hd := hdecomp i (s i c)
    rw [hgs] at hd
    rw [map_zero]
    exact add_right_cancel (b := s i c) (hd.trans (zero_add _).symm)

end ShortExact

namespace LinearSplit

variable {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}

/-- Canonical splitting of `shortExact_extRep ξ`. -/
def ofExtRep {V W : SpeciesRep hB₀} (ξ : Cochain1 V W) :
    LinearSplit (extRepInl ξ) (extRepSnd ξ) where
  sec i := LinearMap.inr (VertexField d i) (W.space i) (V.space i)
  ret i := LinearMap.fst (VertexField d i) (W.space i) (V.space i)
  g_sec _ _ := rfl
  ret_f _ _ := rfl
  ret_sec _ _ := rfl
  decomp _ p := Prod.ext (add_zero p.1) (zero_add p.2)

/-- The 1-cochain `ξ ∈ Cochain1 C A` associated to a vertex-wise linear splitting. -/
def cocycle (sp : LinearSplit f g) : Cochain1 C A :=
  fun i j r ↦
    { toFun := fun x c ↦ sp.ret j (B.act i j r x (sp.sec i c))
      map_add_left' := fun x y c ↦ by rw [BilinAct.map_add_left, map_add]
      map_add_right' := fun x c₁ c₂ ↦ by rw [map_add, BilinAct.map_add_right, map_add]
      map_smul_tgt' := fun a x c ↦ by rw [BilinAct.map_smul_tgt, map_smul]
      map_smul_src' := fun b x c ↦ by rw [BilinAct.map_smul_src, map_smul] }

@[simp]
theorem cocycle_apply (sp : LinearSplit f g) (i j : Fin n) (r : Fin (speciesMult B₀ d i j))
    (x : EdgeField d i j) (c : C.space i) :
    sp.cocycle i j r x c = sp.ret j (B.act i j r x (sp.sec i c)) := rfl

/-- The cocycle of the canonical splitting `ofExtRep ξ` recovers `ξ`. -/
theorem cocycle_ofExtRep {V W : SpeciesRep hB₀} (ξ : Cochain1 V W) :
    (ofExtRep ξ).cocycle = ξ := by
  ext i j r x v
  change W.act i j r x 0 + ξ i j r x v = ξ i j r x v
  simp

/-- Any short exact sequence is isomorphic to `extRep sp.cocycle` via `(a, c) ↦ f(a) + sec(c)`. -/
def isoExtRep (sp : LinearSplit f g) : RepIso (extRep sp.cocycle) B where
  toHom := RepHom.mk' (fun i ↦ (f.apply i).coprod (sp.sec i)) fun i j r x p ↦ by
    change f.apply j (A.act i j r x p.1 + sp.ret j (B.act i j r x (sp.sec i p.2))) +
        sp.sec j (C.act i j r x p.2) =
      B.act i j r x (f.apply i p.1 + sp.sec i p.2)
    rw [map_add, BilinAct.map_add_right, f.comm, add_assoc]
    congr 1
    have hgb : g.apply j (B.act i j r x (sp.sec i p.2)) = C.act i j r x p.2 := by
      rw [g.comm, sp.g_sec]
    rw [← hgb, sp.decomp]
  invHom := RepHom.mk' (fun i ↦ (sp.ret i).prod (g.apply i)) fun i j r x b ↦ by
    change (sp.ret j (B.act i j r x b), g.apply j (B.act i j r x b)) =
      (A.act i j r x (sp.ret i b) + sp.ret j (B.act i j r x (sp.sec i (g.apply i b))),
        C.act i j r x (g.apply i b))
    refine Prod.ext ?_ (g.comm i j r x b)
    conv_lhs => rw [← sp.decomp i b]
    rw [BilinAct.map_add_right, map_add, ← f.comm, sp.ret_f]
  inv_comp := by
    ext i p
    refine Prod.ext ?_ ?_
    · change sp.ret i (f.apply i p.1 + sp.sec i p.2) = p.1
      rw [map_add, sp.ret_f, sp.ret_sec, add_zero]
    · change g.apply i (f.apply i p.1 + sp.sec i p.2) = p.2
      rw [map_add, sp.g_sec]
      have hgf : g.apply i (f.apply i p.1) = 0 := by
        have h0 := sp.decomp i (f.apply i p.1)
        rw [sp.ret_f] at h0
        have h1 : sp.sec i (g.apply i (f.apply i p.1)) = 0 :=
          add_left_cancel (a := f.apply i p.1) (h0.trans (add_zero _).symm)
        have h2 := congr_arg (g.apply i) h1
        rw [sp.g_sec, map_zero] at h2
        exact h2
      rw [hgf, zero_add]
  comp_inv := by
    ext i b
    exact sp.decomp i b

/-- The cohomology class of `sp.cocycle` in `RepExt1 C A` is independent of the chosen splitting. -/
theorem mk_cocycle_eq (sp₁ sp₂ : LinearSplit f g) :
    RepExt1.mk sp₁.cocycle = RepExt1.mk sp₂.cocycle := by
  rw [← sub_eq_zero]
  change RepExt1.mk (sp₁.cocycle - sp₂.cocycle) = 0
  rw [RepExt1.mk_eq_zero_iff]
  refine ⟨fun i ↦ (sp₁.ret i).comp (sp₂.sec i), ?_⟩
  ext i j r x c
  simp only [coboundary_apply, BilinAct.sub_apply,
    BilinAct.compLeft_apply, BilinAct.compRight_apply, LinearMap.comp_apply, Pi.sub_apply,
    cocycle_apply]
  have hs2 : sp₂.sec i c = f.apply i (sp₁.ret i (sp₂.sec i c)) + sp₁.sec i c := by
    have h := (sp₁.decomp i (sp₂.sec i c)).symm
    rw [sp₂.g_sec] at h
    exact h
  have hact1 : B.act i j r x (sp₂.sec i c) =
      f.apply j (A.act i j r x (sp₁.ret i (sp₂.sec i c))) + B.act i j r x (sp₁.sec i c) := by
    conv_lhs => rw [hs2]
    rw [BilinAct.map_add_right, ← f.comm]
  have hact2 : B.act i j r x (sp₂.sec i c) =
      f.apply j (sp₂.ret j (B.act i j r x (sp₂.sec i c))) + sp₂.sec j (C.act i j r x c) := by
    have h := (sp₂.decomp j (B.act i j r x (sp₂.sec i c))).symm
    rw [g.comm, sp₂.g_sec] at h
    exact h
  have hr1 := congr_arg (sp₁.ret j) (hact1.symm.trans hact2)
  rw [map_add, sp₁.ret_f, map_add, sp₁.ret_f] at hr1
  rw [sub_eq_add_zmod2, sub_eq_add_zmod2]
  have hsum : A.act i j r x (sp₁.ret i (sp₂.sec i c)) + sp₁.ret j (B.act i j r x (sp₁.sec i c)) =
      sp₂.ret j (B.act i j r x (sp₂.sec i c)) + sp₁.ret j (sp₂.sec j (C.act i j r x c)) := hr1
  have hadd := congr_arg
    (fun z ↦ z + A.act i j r x (sp₁.ret i (sp₂.sec i c)) +
      sp₂.ret j (B.act i j r x (sp₂.sec i c))) hsum
  calc
    sp₁.ret j (sp₂.sec j (C.act i j r x c)) + A.act i j r x (sp₁.ret i (sp₂.sec i c))
      = sp₂.ret j (B.act i j r x (sp₂.sec i c)) + sp₁.ret j (sp₂.sec j (C.act i j r x c)) +
          A.act i j r x (sp₁.ret i (sp₂.sec i c)) + sp₂.ret j (B.act i j r x (sp₂.sec i c)) := by
        have := add_self_zmod2 (sp₂.ret j (B.act i j r x (sp₂.sec i c)))
        abel_nf
        simp only [two_zsmul, this, add_zero]
    _ = A.act i j r x (sp₁.ret i (sp₂.sec i c)) + sp₁.ret j (B.act i j r x (sp₁.sec i c)) +
          A.act i j r x (sp₁.ret i (sp₂.sec i c)) + sp₂.ret j (B.act i j r x (sp₂.sec i c)) :=
        hadd.symm
    _ = sp₁.ret j (B.act i j r x (sp₁.sec i c)) + sp₂.ret j (B.act i j r x (sp₂.sec i c)) := by
        have := add_self_zmod2 (A.act i j r x (sp₁.ret i (sp₂.sec i c)))
        abel_nf
        simp only [two_zsmul, this, zero_add]

end LinearSplit

namespace ShortExact

variable {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}

/-- The canonical Yoneda extension class of a short exact sequence in `RepExt1 C A`. -/
def extClass (hse : ShortExact f g) : RepExt1 C A :=
  RepExt1.mk hse.linearSplit.cocycle

/-- Any linear splitting of `hse` represents `hse.extClass` in `RepExt1 C A`. -/
theorem extClass_eq_mk_cocycle (hse : ShortExact f g) (sp : LinearSplit f g) :
    hse.extClass = RepExt1.mk sp.cocycle :=
  LinearSplit.mk_cocycle_eq hse.linearSplit sp

/-- The Yoneda extension class of `shortExact_extRep ξ` is `RepExt1.mk ξ`. -/
theorem extClass_extRep {V W : SpeciesRep hB₀} (ξ : Cochain1 V W) :
    (shortExact_extRep ξ).extClass = RepExt1.mk ξ := by
  rw [extClass_eq_mk_cocycle _ (LinearSplit.ofExtRep ξ), LinearSplit.cocycle_ofExtRep]

/-- Covariant connecting homomorphism `RepHom X C →ₗ[ZMod 2] RepExt1 X A`. -/
def connCov (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    RepHom X C →ₗ[ZMod 2] RepExt1 X A where
  toFun h := RepExt1.preComp h hse.extClass
  map_add' h₁ h₂ := RepExt1.preComp_add h₁ h₂ hse.extClass
  map_smul' c h := by
    fin_cases c
    · change RepExt1.preComp ((0 : ZMod 2) • h) hse.extClass = (0 : ZMod 2) • _
      rw [zero_smul, zero_smul, RepExt1.preComp_zero]
    · change RepExt1.preComp ((1 : ZMod 2) • h) hse.extClass = (1 : ZMod 2) • _
      rw [one_smul, one_smul]

/-- Contravariant connecting homomorphism `RepHom A X →ₗ[ZMod 2] RepExt1 C X`. -/
def connContra (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    RepHom A X →ₗ[ZMod 2] RepExt1 C X where
  toFun h := RepExt1.postComp h hse.extClass
  map_add' h₁ h₂ := RepExt1.postComp_add h₁ h₂ hse.extClass
  map_smul' c h := by
    fin_cases c
    · change RepExt1.postComp ((0 : ZMod 2) • h) hse.extClass = (0 : ZMod 2) • _
      rw [zero_smul, zero_smul, RepExt1.postComp_zero]
    · change RepExt1.postComp ((1 : ZMod 2) • h) hse.extClass = (1 : ZMod 2) • _
      rw [one_smul, one_smul]

@[simp]
theorem connCov_apply (hse : ShortExact f g) (X : SpeciesRep hB₀) (h : RepHom X C) :
    hse.connCov X h = RepExt1.preComp h hse.extClass := rfl

@[simp]
theorem connContra_apply (hse : ShortExact f g) (X : SpeciesRep hB₀) (h : RepHom A X) :
    hse.connContra X h = RepExt1.postComp h hse.extClass := rfl

/-- Evaluation of the covariant connecting map on `shortExact_extRep ξ`. -/
theorem connCov_extRep {V W : SpeciesRep hB₀} (ξ : Cochain1 V W) (X : SpeciesRep hB₀)
    (h : RepHom X V) :
    (shortExact_extRep ξ).connCov X h = RepExt1.preComp h (RepExt1.mk ξ) := by
  rw [connCov_apply, extClass_extRep]

/-- Evaluation of the contravariant connecting map on `shortExact_extRep ξ`. -/
theorem connContra_extRep {V W : SpeciesRep hB₀} (ξ : Cochain1 V W) (X : SpeciesRep hB₀)
    (h : RepHom W X) :
    (shortExact_extRep ξ).connContra X h = RepExt1.postComp h (RepExt1.mk ξ) := by
  rw [connContra_apply, extClass_extRep]

/-! ### Covariant Six-Term `Hom`/`Ext1` Exact Sequence -/

/-- Left exactness: `f_* : RepHom X A → RepHom X B` is injective. -/
theorem postComp_hom_injective (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    Function.Injective (RepHom.postComp (U := X) f) := by
  intro u₁ u₂ h
  ext i x
  exact hse.mono i (congr_arg (fun φ : RepHom X B ↦ φ.apply i x) h)

/-- Exactness at `RepHom X B`: `range f_* = ker g_*`. -/
theorem range_postComp_hom_eq_ker (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepHom.postComp (U := X) f) = LinearMap.ker (RepHom.postComp (U := X) g) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.postComp_apply]
  constructor
  · rintro ⟨u, rfl⟩
    rw [← RepHom.comp_assoc, hse.comp_eq_zero, RepHom.zero_comp]
  · intro hv
    let sp := hse.linearSplit
    have hfv : ∀ i x, f.apply i (sp.ret i (v.apply i x)) = v.apply i x := fun i x ↦ by
      have hd := sp.decomp i (v.apply i x)
      have hgv : g.apply i (v.apply i x) = 0 :=
        congr_arg (fun φ : RepHom X C ↦ φ.apply i x) hv
      rw [hgv, map_zero, add_zero] at hd
      exact hd
    refine ⟨RepHom.mk' (fun i ↦ (sp.ret i).comp (v.apply i)) ?_, ?_⟩
    · intro i j r y x
      apply hse.mono j
      simp only [LinearMap.comp_apply, f.comm, hfv]
      exact v.comm i j r y x
    · ext i x
      exact hfv i x

/-- Exactness at `RepHom X C`: `range g_* = ker connCov`. -/
theorem range_postComp_hom_eq_ker_connCov (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepHom.postComp (U := X) g) = LinearMap.ker (hse.connCov X) := by
  let sp := hse.linearSplit
  ext h
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.postComp_apply, connCov_apply,
    hse.extClass_eq_mk_cocycle sp, RepExt1.preComp_mk, RepExt1.mk_eq_zero_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ (sp.ret i).comp (v.apply i), ?_⟩
    ext i j r y x
    simp only [coboundary_apply, cochain1PreComp_apply,
      BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
      LinearMap.comp_apply, LinearSplit.cocycle_apply]
    have hv := sp.decomp i (v.apply i x)
    have hact : B.act i j r y (v.apply i x) =
        f.apply j (A.act i j r y (sp.ret i (v.apply i x))) +
          B.act i j r y (sp.sec i (g.apply i (v.apply i x))) := by
      conv_lhs => rw [← hv]
      rw [BilinAct.map_add_right, ← f.comm]
    have hret := congr_arg (sp.ret j) hact
    rw [← v.comm, map_add, sp.ret_f] at hret
    rw [sub_eq_add_zmod2, hret]
    have hc := add_self_zmod2 (A.act i j r y (sp.ret i (v.apply i x)))
    calc
      A.act i j r y (sp.ret i (v.apply i x)) +
          sp.ret j (B.act i j r y (sp.sec i (g.apply i (v.apply i x)))) +
          A.act i j r y (sp.ret i (v.apply i x))
        = sp.ret j (B.act i j r y (sp.sec i (g.apply i (v.apply i x)))) +
            (A.act i j r y (sp.ret i (v.apply i x)) +
              A.act i j r y (sp.ret i (v.apply i x))) := by abel
      _ = sp.ret j (B.act i j r y (sp.sec i (g.apply i (v.apply i x)))) := by rw [hc, add_zero]
  · rintro ⟨α, hα⟩
    refine ⟨RepHom.mk' (fun i ↦ (f.apply i).comp (α i) + (sp.sec i).comp (h.apply i)) ?_, ?_⟩
    · intro i j r y x
      have hαx := congr_arg
        (fun ξ : Cochain1 X A ↦ ξ i j r y x) hα
      simp only [coboundary_apply, cochain1PreComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
        LinearSplit.cocycle_apply] at hαx
      have hgb : g.apply j (B.act i j r y (sp.sec i (h.apply i x))) =
          h.apply j (X.act i j r y x) := by
        rw [g.comm, sp.g_sec, ← h.comm]
      have hd := sp.decomp j (B.act i j r y (sp.sec i (h.apply i x)))
      rw [hgb] at hd
      simp only [LinearMap.add_apply, LinearMap.comp_apply, BilinAct.map_add_right, ← f.comm]
      rw [← hd, ← add_assoc, ← map_add]
      congr 1
      apply congr_arg (f.apply j)
      rw [sub_eq_add_zmod2] at hαx
      have hc := add_self_zmod2 (A.act i j r y (α i x))
      calc
        α j (X.act i j r y x)
          = α j (X.act i j r y x) + (A.act i j r y (α i x) + A.act i j r y (α i x)) := by
            rw [hc, add_zero]
        _ = A.act i j r y (α i x) + (α j (X.act i j r y x) + A.act i j r y (α i x)) := by abel
        _ = A.act i j r y (α i x) + sp.ret j (B.act i j r y (sp.sec i (h.apply i x))) := by
            rw [hαx]
    · ext i x
      simp only [RepHom.comp_apply, RepHom.mk'_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, sp.g_sec]
      have hgf : g.apply i (f.apply i (α i x)) = 0 :=
        congr_arg (fun φ : RepHom A C ↦ φ.apply i (α i x)) hse.comp_eq_zero
      rw [hgf, zero_add]

/-- Exactness at `RepExt1 X A`: `range connCov = ker f_*`. -/
theorem range_connCov_eq_ker_postComp (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (hse.connCov X) = LinearMap.ker (RepExt1.postComp (U := X) f) := by
  let sp := hse.linearSplit
  ext η
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change RepExt1.mk ξ ∈ LinearMap.range (hse.connCov X) ↔
      RepExt1.mk ξ ∈ LinearMap.ker (RepExt1.postComp (U := X) f)
    simp only [LinearMap.mem_range, LinearMap.mem_ker, connCov_apply,
      hse.extClass_eq_mk_cocycle sp, RepExt1.preComp_mk, RepExt1.postComp_mk,
      RepExt1.mk_eq_zero_iff]
    constructor
    · rintro ⟨h, hh⟩
      have h0 : RepExt1.mk (cochain1PreComp h sp.cocycle - ξ) = 0 := by
        change RepExt1.mk (cochain1PreComp h sp.cocycle) - RepExt1.mk ξ = 0
        exact sub_eq_zero.mpr hh
      rcases (RepExt1.mk_eq_zero_iff _).mp h0 with ⟨α, hα⟩
      refine ⟨fun i ↦ (f.apply i).comp (α i) + (sp.sec i).comp (h.apply i), ?_⟩
      ext i j r y x
      have hαx := congr_arg (fun ζ : Cochain1 X A ↦ ζ i j r y x) hα
      simp only [coboundary_apply, cochain1PreComp_apply, cochain1PostComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply, Pi.sub_apply,
        LinearSplit.cocycle_apply, LinearMap.add_apply, LinearMap.comp_apply] at hαx ⊢
      have hgb : g.apply j (B.act i j r y (sp.sec i (h.apply i x))) =
          h.apply j (X.act i j r y x) := by
        rw [g.comm, sp.g_sec, ← h.comm]
      have hd := sp.decomp j (B.act i j r y (sp.sec i (h.apply i x)))
      rw [hgb] at hd
      rw [BilinAct.map_add_right, ← f.comm, sub_eq_add_zmod2]
      rw [sub_eq_add_zmod2, sub_eq_add_zmod2] at hαx
      have hfα := congr_arg (f.apply j) hαx
      rw [map_add, map_add] at hfα
      have hc : ∀ u : B.space j, u + u = 0 := add_self_zmod2
      calc
        f.apply j (α j (X.act i j r y x)) + sp.sec j (h.apply j (X.act i j r y x)) +
            (f.apply j (A.act i j r y (α i x)) + B.act i j r y (sp.sec i (h.apply i x)))
          = (f.apply j (α j (X.act i j r y x)) + f.apply j (A.act i j r y (α i x))) +
              (sp.sec j (h.apply j (X.act i j r y x)) + B.act i j r y (sp.sec i (h.apply i x))) :=
            by abel
        _ = (f.apply j (sp.ret j (B.act i j r y (sp.sec i (h.apply i x)))) +
              f.apply j (ξ i j r y x)) +
              (sp.sec j (h.apply j (X.act i j r y x)) +
                (f.apply j (sp.ret j (B.act i j r y (sp.sec i (h.apply i x)))) +
                  sp.sec j (h.apply j (X.act i j r y x)))) := by
            rw [hfα]
            congr 2
            exact hd.symm
        _ = f.apply j (ξ i j r y x) +
              (f.apply j (sp.ret j (B.act i j r y (sp.sec i (h.apply i x)))) +
                f.apply j (sp.ret j (B.act i j r y (sp.sec i (h.apply i x))))) +
              (sp.sec j (h.apply j (X.act i j r y x)) +
                sp.sec j (h.apply j (X.act i j r y x))) := by abel
        _ = f.apply j (ξ i j r y x) := by rw [hc, hc, add_zero, add_zero]
    · rintro ⟨β, hβ⟩
      let h : RepHom X C := RepHom.mk' (fun i ↦ (g.apply i).comp (β i)) fun i j r y x ↦ by
        have hβx := congr_arg (fun ζ : Cochain1 X B ↦ g.apply j (ζ i j r y x)) hβ
        simp only [coboundary_apply, cochain1PostComp_apply,
          BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply, map_sub] at hβx
        have hgf : g.apply j (f.apply j (ξ i j r y x)) = 0 :=
          congr_arg (fun φ : RepHom A C ↦ φ.apply j (ξ i j r y x)) hse.comp_eq_zero
        rw [hgf, g.comm] at hβx
        exact sub_eq_zero.mp hβx
      refine ⟨h, ?_⟩
      rw [← sub_eq_zero]
      change RepExt1.mk (cochain1PreComp h sp.cocycle - ξ) = 0
      rw [RepExt1.mk_eq_zero_iff]
      refine ⟨fun i ↦ (sp.ret i).comp (β i), ?_⟩
      ext i j r y x
      have hβx := congr_arg (fun ζ : Cochain1 X B ↦ sp.ret j (ζ i j r y x)) hβ
      simp only [coboundary_apply, cochain1PostComp_apply, cochain1PreComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply, Pi.sub_apply,
        LinearSplit.cocycle_apply, map_sub, sp.ret_f, LinearMap.comp_apply] at hβx ⊢
      have hdec := sp.decomp i (β i x)
      have hact : B.act i j r y (β i x) =
          f.apply j (A.act i j r y (sp.ret i (β i x))) +
            B.act i j r y (sp.sec i (g.apply i (β i x))) := by
        conv_lhs => rw [← hdec]
        rw [BilinAct.map_add_right, ← f.comm]
      rw [hact, map_add, sp.ret_f, sub_eq_add_zmod2] at hβx
      rw [sub_eq_add_zmod2, sub_eq_add_zmod2]
      have hc : ∀ u : A.space j, u + u = 0 := add_self_zmod2
      change sp.ret j (β j (X.act i j r y x)) + A.act i j r y (sp.ret i (β i x)) =
        sp.ret j (B.act i j r y (sp.sec i (g.apply i (β i x)))) + ξ i j r y x
      rw [← hβx]
      calc
        sp.ret j (β j (X.act i j r y x)) + A.act i j r y (sp.ret i (β i x))
          = sp.ret j (β j (X.act i j r y x)) + A.act i j r y (sp.ret i (β i x)) +
              (sp.ret j (B.act i j r y (sp.sec i (g.apply i (β i x)))) +
                sp.ret j (B.act i j r y (sp.sec i (g.apply i (β i x))))) := by
            rw [hc, add_zero]
        _ = sp.ret j (B.act i j r y (sp.sec i (g.apply i (β i x)))) +
              (sp.ret j (β j (X.act i j r y x)) +
                (A.act i j r y (sp.ret i (β i x)) +
                  sp.ret j (B.act i j r y (sp.sec i (g.apply i (β i x)))))) := by abel

/-- Exactness at `RepExt1 X B`: `range f_* = ker g_*`. -/
theorem range_postComp_ext1_eq_ker (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepExt1.postComp (U := X) f) =
      LinearMap.ker (RepExt1.postComp (U := X) g) := by
  let sp := hse.linearSplit
  ext η
  induction η using Submodule.Quotient.induction_on with
  | _ ζ =>
    change RepExt1.mk ζ ∈ LinearMap.range (RepExt1.postComp (U := X) f) ↔
      RepExt1.mk ζ ∈ LinearMap.ker (RepExt1.postComp (U := X) g)
    simp only [LinearMap.mem_range, LinearMap.mem_ker, RepExt1.postComp_mk, RepExt1.mk_eq_zero_iff]
    constructor
    · rintro ⟨θ, hθ⟩
      have h0 : RepExt1.postComp g (RepExt1.postComp f θ) = RepExt1.mk (cochain1PostComp g ζ) := by
        rw [hθ]; rfl
      rw [← RepExt1.postComp_comp, hse.comp_eq_zero, RepExt1.postComp_zero] at h0
      exact (RepExt1.mk_eq_zero_iff _).mp h0.symm
    · rintro ⟨γ, hγ⟩
      let ζ' : Cochain1 X B := ζ - coboundary X B (fun i ↦ (sp.sec i).comp (γ i))
      let ξ : Cochain1 X A := fun i j r ↦ (ζ' i j r).compLeft (sp.ret j)
      refine ⟨RepExt1.mk ξ, ?_⟩
      rw [RepExt1.postComp_mk, ← sub_eq_zero]
      change RepExt1.mk (cochain1PostComp f ξ - ζ) = 0
      rw [RepExt1.mk_eq_zero_iff]
      refine ⟨fun i ↦ (sp.sec i).comp (γ i), ?_⟩
      ext i j r y x
      have hgz' : g.apply j (ζ' i j r y x) = 0 := by
        have hγx := congr_arg (fun ω : Cochain1 X C ↦ ω i j r y x) hγ
        simp only [ζ', coboundary_apply, cochain1PostComp_apply,
          Pi.sub_apply, BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
          LinearMap.comp_apply, map_sub, sp.g_sec, g.comm] at hγx ⊢
        rw [hγx, sub_self]
      have hfz' : f.apply j (sp.ret j (ζ' i j r y x)) = ζ' i j r y x := by
        have hd := sp.decomp j (ζ' i j r y x)
        rw [hgz', map_zero, add_zero] at hd
        exact hd
      simp only [cochain1PostComp_apply, ξ, Pi.sub_apply, BilinAct.sub_apply,
        BilinAct.compLeft_apply]
      rw [hfz']
      simp only [ζ', sub_eq_add_zmod2]
      have hc := add_self_zmod2 (ζ i j r y x)
      calc
        coboundary X B (fun i ↦ (sp.sec i).comp (γ i)) i j r y x
          = coboundary X B (fun i ↦ (sp.sec i).comp (γ i)) i j r y x +
              (ζ i j r y x + ζ i j r y x) := by rw [hc, add_zero]
        _ = ζ i j r y x + coboundary X B (fun i ↦ (sp.sec i).comp (γ i)) i j r y x +
              ζ i j r y x := by abel

/-- **Heredity (covariant)**: `g_* : Ext1(X, B) → Ext1(X, C)` is surjective for every
short exact sequence $0 \to A \to B \xrightarrow{g} C \to 0$. -/
theorem postComp_ext1_surjective (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    Function.Surjective (RepExt1.postComp (U := X) g) := by
  let sp := hse.linearSplit
  intro θ
  induction θ using Submodule.Quotient.induction_on with
  | _ ζ =>
    refine ⟨RepExt1.mk (fun i j r ↦ (ζ i j r).compLeft (sp.sec j)), ?_⟩
    rw [RepExt1.postComp_mk]
    change RepExt1.mk _ = RepExt1.mk ζ
    congr 1
    ext i j r y x
    exact sp.g_sec j (ζ i j r y x)

/-- Covariant heredity: `Ext1(X, -)` vanishing descends along epimorphisms `B ↠ C`. -/
theorem ext1_subsingleton_of_epi {B C : SpeciesRep hB₀} (g : RepHom B C) (hg : g.IsEpi)
    (X : SpeciesRep hB₀) (hB : Subsingleton (RepExt1 X B)) :
    Subsingleton (RepExt1 X C) := by
  have hse : ShortExact (Subrep.ker g).incl g :=
    { mono := (Subrep.ker g).incl_isMono
      epi := hg
      exact := fun i ↦ by
        change LinearMap.range ((LinearMap.ker (g.apply i)).subtype) = LinearMap.ker (g.apply i)
        exact Submodule.range_subtype _ }
  have hsurj := hse.postComp_ext1_surjective X
  refine ⟨fun θ₁ θ₂ ↦ ?_⟩
  rcases hsurj θ₁ with ⟨η₁, rfl⟩
  rcases hsurj θ₂ with ⟨η₂, rfl⟩
  rw [Subsingleton.elim η₁ η₂]

/-! ### Contravariant Six-Term `Hom`/`Ext1` Exact Sequence -/

/-- Left exactness: `g^* : RepHom C X → RepHom B X` is injective. -/
theorem preComp_hom_injective (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    Function.Injective (RepHom.preComp (W := X) g) := by
  intro u₁ u₂ h
  ext i c
  rcases hse.epi i c with ⟨b, rfl⟩
  exact congr_arg (fun φ : RepHom B X ↦ φ.apply i b) h

/-- Exactness at `RepHom B X`: `range g^* = ker f^*`. -/
theorem range_preComp_hom_eq_ker (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepHom.preComp (W := X) g) = LinearMap.ker (RepHom.preComp (W := X) f) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.preComp_apply]
  constructor
  · rintro ⟨u, rfl⟩
    rw [RepHom.comp_assoc, hse.comp_eq_zero, RepHom.comp_zero]
  · intro hv
    let sp := hse.linearSplit
    have hvg : ∀ i b, v.apply i (sp.sec i (g.apply i b)) = v.apply i b := fun i b ↦ by
      have hd := congr_arg (v.apply i) (sp.decomp i b)
      have hvf : v.apply i (f.apply i (sp.ret i b)) = 0 :=
        congr_arg (fun φ : RepHom A X ↦ φ.apply i (sp.ret i b)) hv
      rw [map_add, hvf, zero_add] at hd
      exact hd
    refine ⟨RepHom.mk' (fun i ↦ (v.apply i).comp (sp.sec i)) ?_, ?_⟩
    · intro i j r y c
      have hgb : g.apply j (B.act i j r y (sp.sec i c)) = C.act i j r y c := by
        rw [g.comm, sp.g_sec]
      change v.apply j (sp.sec j (C.act i j r y c)) = X.act i j r y (v.apply i (sp.sec i c))
      rw [← hgb, hvg, v.comm]
    · ext i b
      exact hvg i b

/-- Exactness at `RepHom A X`: `range f^* = ker connContra`. -/
theorem range_preComp_hom_eq_ker_connContra (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepHom.preComp (W := X) f) = LinearMap.ker (hse.connContra X) := by
  let sp := hse.linearSplit
  ext h
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.preComp_apply, connContra_apply,
    hse.extClass_eq_mk_cocycle sp, RepExt1.postComp_mk, RepExt1.mk_eq_zero_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ (v.apply i).comp (sp.sec i), ?_⟩
    ext i j r y c
    simp only [coboundary_apply, cochain1PostComp_apply,
      BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
      LinearMap.comp_apply, LinearSplit.cocycle_apply]
    have hd := sp.decomp j (B.act i j r y (sp.sec i c))
    have hgb : g.apply j (B.act i j r y (sp.sec i c)) = C.act i j r y c := by
      rw [g.comm, sp.g_sec]
    rw [hgb] at hd
    have hv := congr_arg (v.apply j) hd
    rw [map_add, v.comm] at hv
    rw [sub_eq_add_zmod2]
    have hc := add_self_zmod2 (v.apply j (sp.sec j (C.act i j r y c)))
    calc
      v.apply j (sp.sec j (C.act i j r y c)) + X.act i j r y (v.apply i (sp.sec i c))
        = v.apply j (sp.sec j (C.act i j r y c)) +
            (v.apply j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) +
              v.apply j (sp.sec j (C.act i j r y c))) := by rw [hv]
      _ = v.apply j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) +
            (v.apply j (sp.sec j (C.act i j r y c)) +
              v.apply j (sp.sec j (C.act i j r y c))) := by abel
      _ = v.apply j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) := by rw [hc, add_zero]
  · rintro ⟨α, hα⟩
    refine ⟨RepHom.mk' (fun i ↦ (h.apply i).comp (sp.ret i) + (α i).comp (g.apply i)) ?_, ?_⟩
    · intro i j r y b
      have hαc := congr_arg (fun ξ : Cochain1 C X ↦ ξ i j r y (g.apply i b)) hα
      simp only [coboundary_apply, cochain1PostComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
        LinearSplit.cocycle_apply] at hαc
      simp only [LinearMap.add_apply, LinearMap.comp_apply, BilinAct.map_add_right, ← h.comm]
      have hact : B.act i j r y b =
          f.apply j (A.act i j r y (sp.ret i b)) +
            B.act i j r y (sp.sec i (g.apply i b)) := by
        conv_lhs => rw [← sp.decomp i b]
        rw [BilinAct.map_add_right, ← f.comm]
      rw [g.comm, hact, map_add, sp.ret_f, map_add]
      rw [sub_eq_add_zmod2] at hαc
      have hc2 := add_self_zmod2 (α j (C.act i j r y (g.apply i b)))
      calc
        h.apply j (A.act i j r y (sp.ret i b)) +
            h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) +
            α j (C.act i j r y (g.apply i b))
          = h.apply j (A.act i j r y (sp.ret i b)) +
              (α j (C.act i j r y (g.apply i b)) + X.act i j r y (α i (g.apply i b))) +
              α j (C.act i j r y (g.apply i b)) := by rw [← hαc]
        _ = h.apply j (A.act i j r y (sp.ret i b)) + X.act i j r y (α i (g.apply i b)) +
              (α j (C.act i j r y (g.apply i b)) + α j (C.act i j r y (g.apply i b))) := by abel
        _ = h.apply j (A.act i j r y (sp.ret i b)) + X.act i j r y (α i (g.apply i b)) := by
            rw [hc2, add_zero]
    · ext i a
      simp only [RepHom.comp_apply, RepHom.mk'_apply, LinearMap.add_apply, LinearMap.comp_apply,
        sp.ret_f]
      have hgf : g.apply i (f.apply i a) = 0 :=
        congr_arg (fun φ : RepHom A C ↦ φ.apply i a) hse.comp_eq_zero
      rw [hgf, map_zero, add_zero]

/-- Exactness at `RepExt1 C X`: `range connContra = ker g^*`. -/
theorem range_connContra_eq_ker_preComp (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (hse.connContra X) = LinearMap.ker (RepExt1.preComp (W := X) g) := by
  let sp := hse.linearSplit
  ext η
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change RepExt1.mk ξ ∈ LinearMap.range (hse.connContra X) ↔
      RepExt1.mk ξ ∈ LinearMap.ker (RepExt1.preComp (W := X) g)
    simp only [LinearMap.mem_range, LinearMap.mem_ker, connContra_apply,
      hse.extClass_eq_mk_cocycle sp, RepExt1.postComp_mk, RepExt1.preComp_mk,
      RepExt1.mk_eq_zero_iff]
    constructor
    · rintro ⟨h, hh⟩
      have h0 : RepExt1.mk (cochain1PostComp h sp.cocycle - ξ) = 0 := by
        change RepExt1.mk (cochain1PostComp h sp.cocycle) - RepExt1.mk ξ = 0
        exact sub_eq_zero.mpr hh
      rcases (RepExt1.mk_eq_zero_iff _).mp h0 with ⟨α, hα⟩
      refine ⟨fun i ↦ (h.apply i).comp (sp.ret i) + (α i).comp (g.apply i), ?_⟩
      ext i j r y b
      have hαc := congr_arg (fun ζ : Cochain1 C X ↦ ζ i j r y (g.apply i b)) hα
      simp only [coboundary_apply, cochain1PostComp_apply, cochain1PreComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply, Pi.sub_apply,
        LinearSplit.cocycle_apply, LinearMap.add_apply, LinearMap.comp_apply] at hαc ⊢
      have hact : B.act i j r y b =
          f.apply j (A.act i j r y (sp.ret i b)) +
            B.act i j r y (sp.sec i (g.apply i b)) := by
        conv_lhs => rw [← sp.decomp i b]
        rw [BilinAct.map_add_right, ← f.comm]
      rw [g.comm, hact, map_add, sp.ret_f, map_add, BilinAct.map_add_right,
        ← h.comm, sub_eq_add_zmod2]
      rw [sub_eq_add_zmod2, sub_eq_add_zmod2] at hαc
      have hc : ∀ u : X.space j, u + u = 0 := add_self_zmod2
      calc
        h.apply j (A.act i j r y (sp.ret i b)) +
            h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) +
            α j (C.act i j r y (g.apply i b)) +
            (h.apply j (A.act i j r y (sp.ret i b)) + X.act i j r y (α i (g.apply i b)))
          = (α j (C.act i j r y (g.apply i b)) + X.act i j r y (α i (g.apply i b))) +
              h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) +
              (h.apply j (A.act i j r y (sp.ret i b)) +
                h.apply j (A.act i j r y (sp.ret i b))) := by abel
        _ = (h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) +
              ξ i j r y (g.apply i b)) +
              h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) + 0 := by
            rw [hαc, hc]
        _ = ξ i j r y (g.apply i b) +
              (h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b)))) +
                h.apply j (sp.ret j (B.act i j r y (sp.sec i (g.apply i b))))) := by abel
        _ = ξ i j r y (g.apply i b) := by rw [hc, add_zero]
    · rintro ⟨β, hβ⟩
      let h : RepHom A X := RepHom.mk' (fun i ↦ (β i).comp (f.apply i)) fun i j r y a ↦ by
        have hβa := congr_arg (fun ζ : Cochain1 B X ↦ ζ i j r y (f.apply i a)) hβ
        simp only [coboundary_apply, cochain1PreComp_apply,
          BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply] at hβa
        have hgf : g.apply i (f.apply i a) = 0 :=
          congr_arg (fun φ : RepHom A C ↦ φ.apply i a) hse.comp_eq_zero
        rw [hgf, BilinAct.map_zero_right, ← f.comm] at hβa
        exact sub_eq_zero.mp hβa
      refine ⟨h, ?_⟩
      rw [← sub_eq_zero]
      change RepExt1.mk (cochain1PostComp h sp.cocycle - ξ) = 0
      rw [RepExt1.mk_eq_zero_iff]
      refine ⟨fun i ↦ (β i).comp (sp.sec i), ?_⟩
      ext i j r y c
      have hβc := congr_arg (fun ζ : Cochain1 B X ↦ ζ i j r y (sp.sec i c)) hβ
      simp only [coboundary_apply, cochain1PostComp_apply, cochain1PreComp_apply,
        BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply, Pi.sub_apply,
        LinearSplit.cocycle_apply, sp.g_sec, LinearMap.comp_apply] at hβc ⊢
      have hd := sp.decomp j (B.act i j r y (sp.sec i c))
      have hgb : g.apply j (B.act i j r y (sp.sec i c)) = C.act i j r y c := by
        rw [g.comm, sp.g_sec]
      rw [hgb] at hd
      have hβd := congr_arg (β j) hd
      rw [map_add] at hβd
      rw [← hβd, sub_eq_add_zmod2] at hβc
      rw [sub_eq_add_zmod2, sub_eq_add_zmod2]
      have hc : ∀ u : X.space j, u + u = 0 := add_self_zmod2
      change β j (sp.sec j (C.act i j r y c)) + X.act i j r y (β i (sp.sec i c)) =
        β j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) + ξ i j r y c
      rw [← hβc]
      calc
        β j (sp.sec j (C.act i j r y c)) + X.act i j r y (β i (sp.sec i c))
          = β j (sp.sec j (C.act i j r y c)) + X.act i j r y (β i (sp.sec i c)) +
              (β j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) +
                β j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c))))) := by
            rw [hc, add_zero]
        _ = β j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) +
              (β j (f.apply j (sp.ret j (B.act i j r y (sp.sec i c)))) +
                β j (sp.sec j (C.act i j r y c)) + X.act i j r y (β i (sp.sec i c))) := by abel

/-- Exactness at `RepExt1 B X`: `range g^* = ker f^*`. -/
theorem range_preComp_ext1_eq_ker (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    LinearMap.range (RepExt1.preComp (W := X) g) =
      LinearMap.ker (RepExt1.preComp (W := X) f) := by
  let sp := hse.linearSplit
  ext η
  induction η using Submodule.Quotient.induction_on with
  | _ ζ =>
    change RepExt1.mk ζ ∈ LinearMap.range (RepExt1.preComp (W := X) g) ↔
      RepExt1.mk ζ ∈ LinearMap.ker (RepExt1.preComp (W := X) f)
    simp only [LinearMap.mem_range, LinearMap.mem_ker, RepExt1.preComp_mk, RepExt1.mk_eq_zero_iff]
    constructor
    · rintro ⟨θ, hθ⟩
      have h0 : RepExt1.preComp f (RepExt1.preComp g θ) = RepExt1.mk (cochain1PreComp f ζ) := by
        rw [hθ]; rfl
      rw [← RepExt1.preComp_comp, hse.comp_eq_zero, RepExt1.preComp_zero] at h0
      exact (RepExt1.mk_eq_zero_iff _).mp h0.symm
    · rintro ⟨γ, hγ⟩
      let ζ' : Cochain1 B X := ζ - coboundary B X (fun i ↦ (γ i).comp (sp.ret i))
      let ξ : Cochain1 C X := fun i j r ↦ (ζ' i j r).compRight (sp.sec i)
      refine ⟨RepExt1.mk ξ, ?_⟩
      rw [RepExt1.preComp_mk, ← sub_eq_zero]
      change RepExt1.mk (cochain1PreComp g ξ - ζ) = 0
      rw [RepExt1.mk_eq_zero_iff]
      refine ⟨fun i ↦ (γ i).comp (sp.ret i), ?_⟩
      ext i j r y b
      have hzf : ∀ a : A.space i, ζ' i j r y (f.apply i a) = 0 := fun a ↦ by
        have hγa := congr_arg (fun ω : Cochain1 A X ↦ ω i j r y a) hγ
        simp only [ζ', coboundary_apply, cochain1PreComp_apply,
          Pi.sub_apply, BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
          LinearMap.comp_apply, ← f.comm, sp.ret_f] at hγa ⊢
        rw [hγa, sub_self]
      have hzg : ζ' i j r y (sp.sec i (g.apply i b)) = ζ' i j r y b := by
        have hd := congr_arg (ζ' i j r y) (sp.decomp i b)
        rw [BilinAct.map_add_right, hzf, zero_add] at hd
        exact hd
      simp only [cochain1PreComp_apply, ξ, Pi.sub_apply, BilinAct.sub_apply,
        BilinAct.compRight_apply]
      rw [hzg]
      simp only [ζ', sub_eq_add_zmod2]
      have hc := add_self_zmod2 (ζ i j r y b)
      calc
        coboundary B X (fun i ↦ (γ i).comp (sp.ret i)) i j r y b
          = coboundary B X (fun i ↦ (γ i).comp (sp.ret i)) i j r y b +
              (ζ i j r y b + ζ i j r y b) := by rw [hc, add_zero]
        _ = ζ i j r y b + coboundary B X (fun i ↦ (γ i).comp (sp.ret i)) i j r y b +
              ζ i j r y b := by abel

/-- **Heredity (contravariant)**: `f^* : Ext1(B, X) → Ext1(A, X)` is surjective for every
short exact sequence $0 \to A \xrightarrow{f} B \to C \to 0$. -/
theorem preComp_ext1_surjective (hse : ShortExact f g) (X : SpeciesRep hB₀) :
    Function.Surjective (RepExt1.preComp (W := X) f) := by
  let sp := hse.linearSplit
  intro θ
  induction θ using Submodule.Quotient.induction_on with
  | _ ζ =>
    refine ⟨RepExt1.mk (fun i j r ↦ (ζ i j r).compRight (sp.ret i)), ?_⟩
    rw [RepExt1.preComp_mk]
    change RepExt1.mk _ = RepExt1.mk ζ
    congr 1
    ext i j r y a
    change ζ i j r y (sp.ret i (f.apply i a)) = ζ i j r y a
    rw [sp.ret_f]

/-- Contravariant heredity: `Ext1(-, X)` vanishing restricts along monomorphisms `A ↪ B`. -/
theorem ext1_subsingleton_of_mono {A B : SpeciesRep hB₀} (f : RepHom A B) (hf : f.IsMono)
    (X : SpeciesRep hB₀) (hB : Subsingleton (RepExt1 B X)) :
    Subsingleton (RepExt1 A X) := by
  have hse : ShortExact f ((Subrep.im f).quotMk) :=
    { mono := hf
      epi := (Subrep.im f).quotMk_isEpi
      exact := fun i ↦ by
        change LinearMap.range (f.apply i) = LinearMap.ker (LinearMap.range (f.apply i)).mkQ
        exact (Submodule.ker_mkQ _).symm }
  have hsurj := hse.preComp_ext1_surjective X
  refine ⟨fun θ₁ θ₂ ↦ ?_⟩
  rcases hsurj θ₁ with ⟨η₁, rfl⟩
  rcases hsurj θ₂ with ⟨η₂, rfl⟩
  rw [Subsingleton.elim η₁ η₂]

/-! ### Splitting Criteria and Ext-Vanishing Closure -/

/-- A short exact sequence splits on the right iff its Yoneda extension class vanishes. -/
theorem splits_right_iff_extClass_eq_zero (hse : ShortExact f g) :
    (∃ s : RepHom C B, g.comp s = RepHom.id C) ↔ hse.extClass = 0 := by
  have h := congr_arg (fun S : Submodule (ZMod 2) (RepHom C C) ↦ RepHom.id C ∈ S)
    (hse.range_postComp_hom_eq_ker_connCov C)
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.postComp_apply, connCov_apply,
    RepExt1.preComp_id] at h
  exact Iff.of_eq h

/-- A short exact sequence splits on the left iff its Yoneda extension class vanishes. -/
theorem splits_left_iff_extClass_eq_zero (hse : ShortExact f g) :
    (∃ r : RepHom B A, r.comp f = RepHom.id A) ↔ hse.extClass = 0 := by
  have h := congr_arg (fun S : Submodule (ZMod 2) (RepHom A A) ↦ RepHom.id A ∈ S)
    (hse.range_preComp_hom_eq_ker_connContra A)
  simp only [LinearMap.mem_range, LinearMap.mem_ker, RepHom.preComp_apply, connContra_apply,
    RepExt1.postComp_id] at h
  exact Iff.of_eq h

/-- If a short exact sequence splits on the right, then `B ≅ A ⊕ C`. -/
def isoProdOfSplitsRight (hse : ShortExact f g) (s : RepHom C B) (hs : g.comp s = RepHom.id C) :
    RepIso (prodRep A C) B := by
  refine RepIso.ofBijective (prodCoprod f s) ?_ ?_
  · intro i ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    have hg := congr_arg (g.apply i) h
    simp only [prodCoprod_apply, map_add] at hg
    have hgf1 : g.apply i (f.apply i a₁) = 0 :=
      congr_arg (fun φ : RepHom A C ↦ φ.apply i a₁) hse.comp_eq_zero
    have hgf2 : g.apply i (f.apply i a₂) = 0 :=
      congr_arg (fun φ : RepHom A C ↦ φ.apply i a₂) hse.comp_eq_zero
    have hgs1 : g.apply i (s.apply i c₁) = c₁ :=
      congr_arg (fun φ : RepHom C C ↦ φ.apply i c₁) hs
    have hgs2 : g.apply i (s.apply i c₂) = c₂ :=
      congr_arg (fun φ : RepHom C C ↦ φ.apply i c₂) hs
    rw [hgf1, hgf2, hgs1, hgs2, zero_add, zero_add] at hg
    subst hg
    have hfa : f.apply i a₁ = f.apply i a₂ := add_right_cancel h
    exact Prod.ext (hse.mono i hfa) rfl
  · intro i b
    have hker : b - s.apply i (g.apply i b) ∈ LinearMap.ker (g.apply i) := by
      rw [LinearMap.mem_ker, map_sub]
      have hgs : g.apply i (s.apply i (g.apply i b)) = g.apply i b :=
        congr_arg (fun φ : RepHom C C ↦ φ.apply i (g.apply i b)) hs
      rw [hgs, sub_self]
    rw [← hse.exact i] at hker
    rcases hker with ⟨a, ha⟩
    refine ⟨(a, g.apply i b), ?_⟩
    change f.apply i a + s.apply i (g.apply i b) = b
    rw [ha, sub_add_cancel]

/-- Closure of `Ext1(X, -)` vanishing under extensions. -/
theorem ext1_middle_subsingleton_right (hse : ShortExact f g) (X : SpeciesRep hB₀)
    (hA : Subsingleton (RepExt1 X A)) (hC : Subsingleton (RepExt1 X C)) :
    Subsingleton (RepExt1 X B) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  have hg : RepExt1.postComp g (η₁ - η₂) = 0 := Subsingleton.elim _ _
  have hmem : η₁ - η₂ ∈ LinearMap.range (RepExt1.postComp (U := X) f) := by
    rw [hse.range_postComp_ext1_eq_ker X]; exact hg
  rcases hmem with ⟨θ, hθ⟩
  have hθ0 : θ = 0 := Subsingleton.elim _ _
  rw [hθ0, map_zero] at hθ
  exact sub_eq_zero.mp hθ.symm

/-- Closure of `Ext1(-, X)` vanishing under extensions. -/
theorem ext1_middle_subsingleton_left (hse : ShortExact f g) (X : SpeciesRep hB₀)
    (hA : Subsingleton (RepExt1 A X)) (hC : Subsingleton (RepExt1 C X)) :
    Subsingleton (RepExt1 B X) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  have hf : RepExt1.preComp f (η₁ - η₂) = 0 := Subsingleton.elim _ _
  have hmem : η₁ - η₂ ∈ LinearMap.range (RepExt1.preComp (W := X) g) := by
    rw [hse.range_preComp_ext1_eq_ker X]; exact hf
  rcases hmem with ⟨θ, hθ⟩
  have hθ0 : θ = 0 := Subsingleton.elim _ _
  rw [hθ0, map_zero] at hθ
  exact sub_eq_zero.mp hθ.symm

end ShortExact

/-! ### Universal Extensions (Right and Minimal-Left) -/

section UniversalExtensions

/-- Right universal extension $0 \to W \xrightarrow{\iota} E \xrightarrow{\pi} V^{\oplus r} \to 0$
whose covariant connecting map `RepHom V (powRep V r) → RepExt1 V W` is surjective. -/
theorem exists_univExt_right (V W : SpeciesRep hB₀) :
    ∃ (r : ℕ) (E : SpeciesRep hB₀) (ι : RepHom W E) (π : RepHom E (powRep V r))
      (hse : ShortExact ι π), Function.Surjective (hse.connCov V) := by
  let b := Module.finBasis (ZMod 2) (RepExt1 V W)
  let r := Module.finrank (ZMod 2) (RepExt1 V W)
  let ξ : Fin r → Cochain1 V W := fun t ↦ (Submodule.Quotient.mk_surjective _ (b t)).choose
  have hξ : ∀ t, RepExt1.mk (ξ t) = b t :=
    fun t ↦ (Submodule.Quotient.mk_surjective _ (b t)).choose_spec
  let Ξ : Cochain1 (powRep V r) W := fun i j q ↦
    { toFun := fun x u ↦ ∑ t : Fin r, ξ t i j q x (u t)
      map_add_left' := fun x y u ↦ by simp [Finset.sum_add_distrib]
      map_add_right' := fun x u₁ u₂ ↦ by
        change ∑ t : Fin r, ξ t i j q x (u₁ t + u₂ t) = _
        simp [Finset.sum_add_distrib]
      map_smul_tgt' := fun c x u ↦ by simp [Finset.smul_sum]
      map_smul_src' := fun c x u ↦ by
        refine Finset.sum_congr rfl fun t _ ↦ BilinAct.map_smul_src _ _ _ _ }
  refine ⟨r, extRep Ξ, extRepInl Ξ, extRepSnd Ξ, shortExact_extRep Ξ, ?_⟩
  intro η
  have hcomp : ∀ t : Fin r,
      RepExt1.preComp (piIncl (fun _ : Fin r ↦ V) t) (RepExt1.mk Ξ) = b t := fun t ↦ by
    rw [RepExt1.preComp_mk, ← hξ t]
    congr 1
    ext i j q x v
    change (∑ s : Fin r, ξ s i j q x (Pi.single (M := fun _ ↦ V.space i) t v s)) = ξ t i j q x v
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst; rw [Pi.single_eq_of_ne (M := fun _ ↦ V.space i) hst, BilinAct.map_zero_right]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  refine ⟨∑ t : Fin r, (b.repr η t) • piIncl (fun _ : Fin r ↦ V) t, ?_⟩
  rw [map_sum]
  calc
    ∑ t : Fin r, (shortExact_extRep Ξ).connCov V
        ((b.repr η t) • piIncl (fun _ : Fin r ↦ V) t)
      = ∑ t : Fin r, (b.repr η t) • b t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, ShortExact.connCov_extRep, hcomp t]
    _ = η := b.sum_repr η

/-- Minimal left universal extension
$0 \to X^{\oplus s} \xrightarrow{\iota} Z \xrightarrow{\pi} Y \to 0$
when every nonzero endomorphism of `X` has a left inverse: the contravariant connecting map
`RepHom (powRep X s) X → RepExt1 Y X` is **bijective** (so `preComp ι = 0`). -/
theorem exists_minUnivExt_left {X Y : SpeciesRep hB₀}
    (hdiv : ∀ f : RepHom X X, f ≠ 0 → ∃ g : RepHom X X, g.comp f = RepHom.id X) :
    ∃ (s : ℕ) (Z : SpeciesRep hB₀) (ι : RepHom (powRep X s) Z) (π : RepHom Z Y)
      (hse : ShortExact ι π), Function.Bijective (hse.connContra X) := by
  classical
  let P : ℕ → Prop := fun s ↦ ∃ η : Fin s → RepExt1 Y X,
    ∀ θ : RepExt1 Y X, ∃ f : Fin s → RepHom X X,
      ∑ t : Fin s, RepExt1.postComp (f t) (η t) = θ
  have hex : ∃ s, P s := by
    let b := Module.finBasis (ZMod 2) (RepExt1 Y X)
    refine ⟨Module.finrank (ZMod 2) (RepExt1 Y X), fun t ↦ b t, fun θ ↦ ?_⟩
    refine ⟨fun t ↦ (b.repr θ t) • RepHom.id X, ?_⟩
    calc
      ∑ t, RepExt1.postComp ((b.repr θ t) • RepHom.id X) (b t)
        = ∑ t, (b.repr θ t) • b t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          generalize b.repr θ t = c
          fin_cases c
          · change RepExt1.postComp ((0 : ZMod 2) • RepHom.id X) (b t) = (0 : ZMod 2) • b t
            rw [zero_smul, zero_smul, RepExt1.postComp_zero]
          · change RepExt1.postComp ((1 : ZMod 2) • RepHom.id X) (b t) = (1 : ZMod 2) • b t
            rw [one_smul, one_smul, RepExt1.postComp_id]
      _ = θ := b.sum_repr θ
  have hs : P (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ P k := fun k hk ↦ Nat.find_min hex hk
  generalize hs_def : Nat.find hex = s at hs hmin
  clear hs_def
  rcases hs with ⟨η, hη⟩
  let ξ : Fin s → Cochain1 Y X := fun t ↦ (Submodule.Quotient.mk_surjective _ (η t)).choose
  have hξ : ∀ t, RepExt1.mk (ξ t) = η t :=
    fun t ↦ (Submodule.Quotient.mk_surjective _ (η t)).choose_spec
  let Ξ : Cochain1 Y (powRep X s) := fun i j q ↦
    { toFun := fun x y t ↦ ξ t i j q x y
      map_add_left' := fun x₁ x₂ y ↦ by funext t; exact BilinAct.map_add_left _ _ _ _
      map_add_right' := fun x y₁ y₂ ↦ by funext t; exact BilinAct.map_add_right _ _ _ _
      map_smul_tgt' := fun c x y ↦ by funext t; exact BilinAct.map_smul_tgt _ _ _ _
      map_smul_src' := fun c x y ↦ by funext t; exact BilinAct.map_smul_src _ _ _ _ }
  have hproj : ∀ t : Fin s,
      RepExt1.postComp (piProj (fun _ : Fin s ↦ X) t) (RepExt1.mk Ξ) = η t := fun t ↦ by
    rw [RepExt1.postComp_mk, ← hξ t]
    rfl
  have heval : ∀ h : RepHom (powRep X s) X,
      (shortExact_extRep Ξ).connContra X h =
        ∑ t : Fin s, RepExt1.postComp (h.comp (piIncl (fun _ : Fin s ↦ X) t)) (η t) := by
    intro h
    rw [ShortExact.connContra_extRep]
    have hsum : h = ∑ t : Fin s,
        (h.comp (piIncl (fun _ : Fin s ↦ X) t)).comp (piProj (fun _ : Fin s ↦ X) t) := by
      calc
        h = h.comp (RepHom.id (powRep X s)) := (RepHom.comp_id h).symm
        _ = h.comp (∑ t : Fin s, (piIncl (fun _ : Fin s ↦ X) t).comp
              (piProj (fun _ : Fin s ↦ X) t)) := by rw [sum_piIncl_comp_piProj]
        _ = ∑ t : Fin s, (h.comp (piIncl (fun _ : Fin s ↦ X) t)).comp
              (piProj (fun _ : Fin s ↦ X) t) := by
            ext i v
            rw [RepHom.comp_apply, RepHom.apply_sum, map_sum, RepHom.apply_sum]
            rfl
    have hpostSum : ∀ (S : Finset (Fin s)) (φ : Fin s → RepHom (powRep X s) X),
        RepExt1.postComp (∑ t ∈ S, φ t) (RepExt1.mk Ξ) =
          ∑ t ∈ S, RepExt1.postComp (φ t) (RepExt1.mk Ξ) := by
      intro S φ
      induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, RepExt1.postComp_zero]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RepExt1.postComp_add, ih]
    conv_lhs => rw [hsum]
    rw [hpostSum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [RepExt1.postComp_comp, hproj t]
  refine ⟨s, extRep Ξ, extRepInl Ξ, extRepSnd Ξ, shortExact_extRep Ξ, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro h hh
    by_contra hne
    have hex_t : ∃ t₀ : Fin s, h.comp (piIncl (fun _ : Fin s ↦ X) t₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      have h0 : (homPiLeft (fun _ : Fin s ↦ X) X) h = 0 := funext hall
      exact (homPiLeft (fun _ : Fin s ↦ X) X).map_eq_zero_iff.mp h0
    rcases hex_t with ⟨t₀, ht₀⟩
    rcases hdiv _ ht₀ with ⟨g, hg⟩
    cases s with
    | zero => exact Fin.elim0 t₀
    | succ s' =>
      apply hmin s' (Nat.lt_succ_self s')
      refine ⟨fun u : Fin s' ↦ η (t₀.succAbove u), fun θ ↦ ?_⟩
      rcases hη θ with ⟨f, hf⟩
      have hrel0 : RepExt1.postComp g ((shortExact_extRep Ξ).connContra X h) = 0 := by
        rw [hh, map_zero]
      rw [heval, map_sum] at hrel0
      have hsplit := Fin.sum_univ_succAbove
        (fun t : Fin (s' + 1) ↦ RepExt1.postComp g
          (RepExt1.postComp (h.comp (piIncl (fun _ : Fin (s' + 1) ↦ X) t)) (η t))) t₀
      rw [hsplit, ← RepExt1.postComp_comp, hg, RepExt1.postComp_id] at hrel0
      have hηt₀ : η t₀ = ∑ u : Fin s',
          RepExt1.postComp (g.comp (h.comp (piIncl (fun _ : Fin (s' + 1) ↦ X) (t₀.succAbove u))))
            (η (t₀.succAbove u)) := by
        have h1 := eq_neg_of_add_eq_zero_left hrel0
        rw [neg_eq_self_zmod2] at h1
        refine h1.trans (Finset.sum_congr rfl fun u _ ↦ (RepExt1.postComp_comp _ _ _).symm)
      refine ⟨fun u ↦ f (t₀.succAbove u) +
          (f t₀).comp (g.comp (h.comp (piIncl (fun _ : Fin (s' + 1) ↦ X) (t₀.succAbove u)))), ?_⟩
      have hfsplit := Fin.sum_univ_succAbove
        (fun t : Fin (s' + 1) ↦ RepExt1.postComp (f t) (η t)) t₀
      calc
        ∑ u : Fin s', RepExt1.postComp
            (f (t₀.succAbove u) +
              (f t₀).comp (g.comp (h.comp (piIncl (fun _ : Fin (s' + 1) ↦ X) (t₀.succAbove u)))))
            (η (t₀.succAbove u))
          = (∑ u : Fin s', RepExt1.postComp (f (t₀.succAbove u)) (η (t₀.succAbove u))) +
              ∑ u : Fin s', RepExt1.postComp (f t₀)
                (RepExt1.postComp
                  (g.comp (h.comp (piIncl (fun _ : Fin (s' + 1) ↦ X) (t₀.succAbove u))))
                  (η (t₀.succAbove u))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [RepExt1.postComp_add, RepExt1.postComp_comp]
        _ = (∑ u : Fin s', RepExt1.postComp (f (t₀.succAbove u)) (η (t₀.succAbove u))) +
              RepExt1.postComp (f t₀) (η t₀) := by rw [← map_sum, ← hηt₀]
        _ = RepExt1.postComp (f t₀) (η t₀) +
              ∑ u : Fin s', RepExt1.postComp (f (t₀.succAbove u)) (η (t₀.succAbove u)) :=
            add_comm _ _
        _ = θ := hfsplit.symm.trans hf
  · intro θ
    rcases hη θ with ⟨f, hf⟩
    refine ⟨piCoprod f, ?_⟩
    rw [heval]
    have hcomp : ∀ t : Fin s, (piCoprod f).comp (piIncl (fun _ : Fin s ↦ X) t) = f t := fun t ↦
      congr_fun ((homPiLeft (fun _ : Fin s ↦ X) X).apply_symm_apply f) t
    simp_rw [hcomp]
    exact hf

end UniversalExtensions

/-! ### Nontrivial Witness for `LinearSplit` and Split vs. Non-Split Extensions -/

section Witnesses

/-- Nontrivial witness on the rank-$2$ type-$A_2$ species (`Fin 2`, `d = (1, 1)`):
exhibits two concrete extensions of `simpleRep hB₀ 0` by `simpleRep hB₀ 1`, each carrying a
`LinearSplit`, where the trivial cochain yields a split short exact sequence (`extClass = 0`)
and a nonzero cochain yields a non-split short exact sequence (`extClass ≠ 0`, no morphism
section). -/
theorem exists_nontrivial_linearSplit_split_and_nonsplit :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1))
      (ξ₀ ξ₁ : Cochain1 (simpleRep hB₀ 0) (simpleRep hB₀ 1)),
      Nonempty (LinearSplit (extRepInl ξ₀) (extRepSnd ξ₀)) ∧
      Nonempty (LinearSplit (extRepInl ξ₁) (extRepSnd ξ₁)) ∧
      (∃ s : RepHom (simpleRep hB₀ 0) (extRep ξ₀),
        (extRepSnd ξ₀).comp s = RepHom.id (simpleRep hB₀ 0)) ∧
      ¬ (∃ s : RepHom (simpleRep hB₀ 0) (extRep ξ₁),
        (extRepSnd ξ₁).comp s = RepHom.id (simpleRep hB₀ 0)) := by
  let d : Fin 2 → ℤ := fun _ ↦ 1
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hB₀ : B₀.IsSkewSymmetrizer d :=
    ⟨fun _ ↦ by norm_num [d], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀, d]⟩
  let S₀ : SpeciesRep hB₀ := simpleRep hB₀ 0
  let S₁ : SpeciesRep hB₀ := simpleRep hB₀ 1
  have hhom : Module.finrank (ZMod 2) (RepHom S₀ S₁) = 0 := by
    have hsub : Subsingleton (RepHom S₀ S₁) := ⟨fun f g ↦ by
      ext i v
      fin_cases i
      · change (f.apply 0 v : PLift ((0 : Fin 2) = 1) → VertexField d 0) = g.apply 0 v
        funext p; exact absurd p.down (by decide)
      · have hv : v = 0 := by funext p; exact absurd p.down (by decide)
        rw [hv, map_zero, map_zero]⟩
    exact Module.finrank_zero_of_subsingleton
  have heul : eulerOp B₀ d S₀.dimVec S₁.dimVec = -1 := by
    rw [eulerOp_def, dimVec_simpleRep, dimVec_simpleRep]
    simp [Fin.sum_univ_two, B₀, d, posPart_def]
  have hext : Module.finrank (ZMod 2) (RepExt1 S₀ S₁) = 1 := by
    have h := finrank_hom_sub_finrank_ext1 S₀ S₁
    rw [hhom, heul] at h
    omega
  have hnt : Nontrivial (RepExt1 S₀ S₁) :=
    (Module.finrank_pos_iff (R := ZMod 2)).mp (by omega)
  obtain ⟨η, hη⟩ := exists_ne (0 : RepExt1 S₀ S₁)
  obtain ⟨ξ₁, hξ₁⟩ := Submodule.Quotient.mk_surjective _ η
  have hmk1 : RepExt1.mk ξ₁ ≠ 0 := by
    change Submodule.Quotient.mk ξ₁ ≠ 0
    rw [hξ₁]
    exact hη
  refine ⟨B₀, hB₀, 0, ξ₁, ⟨LinearSplit.ofExtRep 0⟩, ⟨LinearSplit.ofExtRep ξ₁⟩, ?_, ?_⟩
  · rw [(shortExact_extRep (0 : Cochain1 S₀ S₁)).splits_right_iff_extClass_eq_zero,
      ShortExact.extClass_extRep]
    rfl
  · rw [(shortExact_extRep ξ₁).splits_right_iff_extClass_eq_zero, ShortExact.extClass_extRep]
    exact hmk1

end Witnesses

end SpeciesRep

end TauCeti
