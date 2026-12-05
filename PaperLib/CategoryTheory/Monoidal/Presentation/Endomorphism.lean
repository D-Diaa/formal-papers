module

public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.CategoryTheory.EqToHom
public import PaperLib.CategoryTheory.Monoidal.Presentation.Basic

/-!
# Category and Tensor Presentations from Endomorphism Monoids

Formalizes East's category presentation theorem constructing a category presentation
`Cat⟨Γ : Ω⟩` of a small `ℕ`-object category `C` from presentations of its endomorphism monoids
`EndMonoid C n` along section-retraction pairs `(λ_n, ρ_n)`, together with East's tensor
category presentation conversion theorem converting a category presentation into a strict tensor
presentation `TCat⟨Δ : Ξ⟩`.

## Main declarations
- `PaperLib.CategoryTheory.HasMonoidPresentation`,
  `PaperLib.CategoryTheory.HasMonoidPresentation.quotientMulEquiv`
- `PaperLib.CategoryTheory.NatCat.hom_nonempty_of_section_retraction`
- `PaperLib.CategoryTheory.EndoEdge`, `PaperLib.CategoryTheory.endoSrc`,
  `PaperLib.CategoryTheory.endoTgt`, `PaperLib.CategoryTheory.embedWord`,
  `PaperLib.CategoryTheory.lamChain`, `PaperLib.CategoryTheory.rhoChain`,
  `PaperLib.CategoryTheory.endoLift`
- `PaperLib.CategoryTheory.hasNatCatPresentation_of_endomorphism`
- `PaperLib.CategoryTheory.whiskerTensorEdge`,
  `PaperLib.CategoryTheory.hasTensorCatPresentation_of_natCatPresentation`,
  `PaperLib.CategoryTheory.hasTensorCatPresentation_of_endomorphism`
-/

public section
universe u v w
namespace PaperLib.CategoryTheory
open _root_.CategoryTheory

section MonoidPresentation
/-- `M` has monoid presentation `Mon⟨X : R⟩` via `φ : FreeMonoid X →* M` when `φ` is surjective
with kernel `conGen (fun u v ↦ (u, v) ∈ R)`. -/
@[expose] def HasMonoidPresentation {X : Type u} {M : Type v} [Monoid M]
    (R : Set (FreeMonoid X × FreeMonoid X)) (φ : FreeMonoid X →* M) : Prop :=
  Function.Surjective φ ∧ ∀ u v : FreeMonoid X, φ u = φ v ↔ conGen (fun u v ↦ (u, v) ∈ R) u v

theorem hasMonoidPresentation_def {X : Type u} {M : Type v} [Monoid M]
    (R : Set (FreeMonoid X × FreeMonoid X)) (φ : FreeMonoid X →* M) :
    HasMonoidPresentation R φ = (Function.Surjective φ ∧
      ∀ u v : FreeMonoid X, φ u = φ v ↔ conGen (fun u v ↦ (u, v) ∈ R) u v) := rfl

/-- Canonical monoid isomorphism `PresentedMonoid (fun u v ↦ (u, v) ∈ R) ≃* M` induced by a
monoid presentation. -/
@[expose] noncomputable def HasMonoidPresentation.quotientMulEquiv {X : Type u} {M : Type v}
    [Monoid M] {R : Set (FreeMonoid X × FreeMonoid X)} {φ : FreeMonoid X →* M}
    (hφ : HasMonoidPresentation R φ) : PresentedMonoid (fun u v ↦ (u, v) ∈ R) ≃* M :=
  have hle : conGen (fun u v ↦ (u, v) ∈ R) ≤ Con.ker φ :=
    Con.conGen_le.2 fun u v h ↦ (hφ.2 u v).mpr (ConGen.Rel.of u v h)
  MulEquiv.ofBijective (Con.lift (conGen (fun u v ↦ (u, v) ∈ R)) φ hle)
    ⟨fun x y hxy ↦ by
      induction x using PresentedMonoid.inductionOn with | _ u =>
      induction y using PresentedMonoid.inductionOn with | _ v =>
      exact PresentedMonoid.mk_eq_mk_iff.2 ((hφ.2 u v).mp hxy),
    fun m ↦ let ⟨u, hu⟩ := hφ.1 m; ⟨PresentedMonoid.mk _ u, hu⟩⟩
end MonoidPresentation

section HomNonempty
/-- Assumption `(A1)` (non-emptiness of all hom-sets `{a : C // dom a = m ∧ cod a = n}`) follows
from step morphisms `lam : n → n + 1` and `rho : n + 1 → n` (`(A2)`). -/
theorem NatCat.hom_nonempty_of_section_retraction {C : Type u} [NatCat C]
    (lam rho : ℕ → C) (hlam_dom : ∀ n, dom (lam n) = n) (hlam_cod : ∀ n, cod (lam n) = n + 1)
    (hrho_dom : ∀ n, dom (rho n) = n + 1) (hrho_cod : ∀ n, cod (rho n) = n) (m n : ℕ) :
    Nonempty { a : C // dom a = m ∧ cod a = n } := by
  have down : ∀ k, { a : C // dom a = k ∧ cod a = 0 } := fun k ↦ by
    induction k with
    | zero => exact ⟨idMor 0, dom_idMor 0, cod_idMor 0⟩
    | succ k ih => exact ⟨comp (rho k) ih.1 ((hrho_cod k).trans ih.2.1.symm),
        (dom_comp _).trans (hrho_dom k), (cod_comp _).trans ih.2.2⟩
  have up : ∀ k, { a : C // dom a = 0 ∧ cod a = k } := fun k ↦ by
    induction k with
    | zero => exact ⟨idMor 0, dom_idMor 0, cod_idMor 0⟩
    | succ k ih => exact ⟨comp ih.1 (lam k) (ih.2.2.trans (hlam_dom k).symm),
        (dom_comp _).trans ih.2.1, (cod_comp _).trans (hlam_cod k)⟩
  exact ⟨⟨comp (down m).1 (up n).1 ((down m).2.2.trans (up n).2.1.symm),
    (dom_comp _).trans (down m).2.1, (cod_comp _).trans (up n).2.2⟩⟩
end HomNonempty

/-- Edge type of East's endomorphism digraph `Γ`: `(n, true)` represents `λ_n : n → n + 1`,
`(n, false)` represents `ρ_n : n + 1 → n`, and `⟨n, x⟩` represents `x ∈ X n` at vertex `n`. -/
abbrev EndoEdge (X : ℕ → Type u) : Type u := (ℕ × Bool) ⊕ (Σ n : ℕ, X n)

section EndoDigraph
variable {X : ℕ → Type u}

/-- Source map `d : EndoEdge X → ℕ` of the endomorphism digraph `Γ`. -/
@[expose, reducible] def endoSrc : EndoEdge X → ℕ
  | .inl (n, true) => n
  | .inl (n, false) => n + 1
  | .inr ⟨n, _⟩ => n

/-- Target map `r : EndoEdge X → ℕ` of the endomorphism digraph `Γ`. -/
@[expose, reducible] def endoTgt : EndoEdge X → ℕ
  | .inl (n, true) => n + 1
  | .inl (n, false) => n
  | .inr ⟨n, _⟩ => n

/-- The generator morphism `λ_n : n → n + 1` in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def endoLam (n : ℕ) : FreeNatCat (endoSrc (X := X)) endoTgt :=
  FreeNatCat.of (.inl (n, true))

/-- The generator morphism `ρ_n : n + 1 → n` in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def endoRho (n : ℕ) : FreeNatCat (endoSrc (X := X)) endoTgt :=
  FreeNatCat.of (.inl (n, false))

/-- The generator endomorphism `x : n → n` (`x ∈ X n`) in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def endoGen (n : ℕ) (x : X n) : FreeNatCat (endoSrc (X := X)) endoTgt :=
  FreeNatCat.of (.inr ⟨n, x⟩)

/-- Defining equation for `endoLam`. -/
theorem endoLam_def (n : ℕ) :
    endoLam (X := X) n = FreeNatCat.of (.inl (n, true)) := rfl

/-- Defining equation for `endoRho`. -/
theorem endoRho_def (n : ℕ) :
    endoRho (X := X) n = FreeNatCat.of (.inl (n, false)) := rfl

/-- Defining equation for `endoGen`. -/
theorem endoGen_def (n : ℕ) (x : X n) :
    endoGen n x = FreeNatCat.of (.inr ⟨n, x⟩) := rfl

@[simp] theorem dom_endoLam (n : ℕ) : NatCat.dom (endoLam (X := X) n) = n := rfl

@[simp] theorem cod_endoLam (n : ℕ) : NatCat.cod (endoLam (X := X) n) = n + 1 := rfl

@[simp] theorem dom_endoRho (n : ℕ) : NatCat.dom (endoRho (X := X) n) = n + 1 := rfl

@[simp] theorem cod_endoRho (n : ℕ) : NatCat.cod (endoRho (X := X) n) = n := rfl

@[simp] theorem dom_endoGen (n : ℕ) (x : X n) : NatCat.dom (endoGen n x) = n := rfl

@[simp] theorem cod_endoGen (n : ℕ) (x : X n) : NatCat.cod (endoGen n x) = n := rfl

/-- Monoid homomorphism embedding words over `X n` into `EndMonoid (FreeNatCat endoSrc endoTgt) n`.
-/
@[expose] def embedEndMonoid (n : ℕ) :
    FreeMonoid (X n) →* NatCat.EndMonoid (FreeNatCat (endoSrc (X := X)) endoTgt) n :=
  FreeMonoid.lift fun x ↦ ⟨endoGen n x, rfl, rfl⟩

/-- Embedding of a word `u : FreeMonoid (X n)` as a path `n → n` in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def embedWord (n : ℕ) (u : FreeMonoid (X n)) : FreeNatCat (endoSrc (X := X)) endoTgt :=
  (embedEndMonoid n u).1

@[simp] theorem dom_embedWord (n : ℕ) (u : FreeMonoid (X n)) :
    NatCat.dom (embedWord n u) = n := (embedEndMonoid n u).2.1

@[simp] theorem cod_embedWord (n : ℕ) (u : FreeMonoid (X n)) :
    NatCat.cod (embedWord n u) = n := (embedEndMonoid n u).2.2

@[simp] theorem embedWord_one (n : ℕ) : embedWord (X := X) n 1 = NatCat.idMor n := rfl

@[simp] theorem embedWord_of (n : ℕ) (x : X n) : embedWord n (FreeMonoid.of x) = endoGen n x :=
  NatCat.idMor_comp (endoGen n x)

theorem embedWord_mul (n : ℕ) (u v : FreeMonoid (X n)) :
    embedWord n (u * v) = NatCat.comp (embedWord n u) (embedWord n v) (by simp) := by
  unfold embedWord; rw [map_mul]; rfl

/-- Object `n : ℕ` viewed in `NatCat.NatCatObj Q`. -/
abbrev nObj (Q : Type v) (n : ℕ) : NatCat.NatCatObj Q := ⟨n⟩

/-- Upward chain `λ_m ∘ ⋯ ∘ λ_{m+d-1} : m → m + d` in `NatCatObj Q`. -/
@[expose] def objLamChain {Q : Type v} [NatCat Q] (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1))
    (m : ℕ) : ∀ d : ℕ, nObj Q m ⟶ nObj Q (m + d)
  | 0 => 𝟙 (nObj Q m)
  | d + 1 => objLamChain qlam m d ≫ qlam (m + d)

/-- Downward chain `ρ_{n+d-1} ∘ ⋯ ∘ ρ_n : n + d → n` in `NatCatObj Q`. -/
@[expose] def objRhoChain {Q : Type v} [NatCat Q] (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (n : ℕ) : ∀ d : ℕ, nObj Q (n + d) ⟶ nObj Q n
  | 0 => 𝟙 (nObj Q n)
  | d + 1 => qrho (n + d) ≫ objRhoChain qrho n d

/-- Upward chain `λ_m ∘ ⋯ ∘ λ_{m+d-1} : m → m + d` in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def lamChain (m d : ℕ) :
    { p : FreeNatCat (endoSrc (X := X)) endoTgt // NatCat.dom p = m ∧ NatCat.cod p = m + d } :=
  objLamChain (fun n ↦ ⟨endoLam n, rfl, rfl⟩) m d

/-- Downward chain `ρ_{n+d-1} ∘ ⋯ ∘ ρ_n : n + d → n` in `FreeNatCat endoSrc endoTgt`. -/
@[expose] def rhoChain (n d : ℕ) :
    { p : FreeNatCat (endoSrc (X := X)) endoTgt // NatCat.dom p = n + d ∧ NatCat.cod p = n } :=
  objRhoChain (fun k ↦ ⟨endoRho k, rfl, rfl⟩) n d

/-- Canonical morphism `φ : FreeNatCat endoSrc endoTgt → C` interpreting `λ_n`, `ρ_n`, and `X_n`. -/
@[expose] def endoLift {C : Type v} [NatCat C] (lam rho : ℕ → C)
    (hlam_dom : ∀ n, NatCat.dom (lam n) = n) (hlam_cod : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrho_dom : ∀ n, NatCat.dom (rho n) = n + 1) (hrho_cod : ∀ n, NatCat.cod (rho n) = n)
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n) :
    NatCatHom (FreeNatCat (endoSrc (X := X)) endoTgt) C :=
  FreeNatCat.lift
    (fun | .inl (n, true) => lam n | .inl (n, false) => rho n
         | .inr ⟨n, x⟩ => (φ_end n (FreeMonoid.of x)).1)
    (fun | .inl (n, true) => hlam_dom n | .inl (n, false) => hrho_dom n
         | .inr ⟨n, x⟩ => (φ_end n (FreeMonoid.of x)).2.1)
    (fun | .inl (n, true) => hlam_cod n | .inl (n, false) => hrho_cod n
         | .inr ⟨n, x⟩ => (φ_end n (FreeMonoid.of x)).2.2)

@[simp] theorem endoLift_lam {C : Type v} [NatCat C] (lam rho : ℕ → C)
    (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n) (n : ℕ) :
    endoLift lam rho hld hlc hrd hrc φ_end (endoLam n) = lam n :=
  FreeNatCat.lift_of (src := endoSrc) (tgt := endoTgt) _ _ _ (Sum.inl (n, true))

@[simp] theorem endoLift_rho {C : Type v} [NatCat C] (lam rho : ℕ → C)
    (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n) (n : ℕ) :
    endoLift lam rho hld hlc hrd hrc φ_end (endoRho n) = rho n :=
  FreeNatCat.lift_of (src := endoSrc) (tgt := endoTgt) _ _ _ (Sum.inl (n, false))

@[simp] theorem endoLift_gen {C : Type v} [NatCat C] (lam rho : ℕ → C)
    (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n) (n : ℕ) (x : X n) :
    endoLift lam rho hld hlc hrd hrc φ_end (endoGen n x) = (φ_end n (FreeMonoid.of x)).1 :=
  FreeNatCat.lift_of (src := endoSrc) (tgt := endoTgt) _ _ _ (Sum.inr ⟨n, x⟩)

@[simp] theorem endoLift_embedWord {C : Type v} [NatCat C] (lam rho : ℕ → C)
    (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n) (n : ℕ) (u : FreeMonoid (X n)) :
    endoLift lam rho hld hlc hrd hrc φ_end (embedWord n u) = (φ_end n u).1 := by
  let ψ := (endoLift lam rho hld hlc hrd hrc φ_end).toEndMonoidHom n
  have hhom : ψ.comp (embedEndMonoid n) = φ_end n :=
    FreeMonoid.hom_eq fun x ↦ NatCat.EndMonoid.ext <| by
      change endoLift lam rho hld hlc hrd hrc φ_end (embedWord n (FreeMonoid.of x)) = _
      rw [embedWord_of, endoLift_gen]
  exact congrArg Subtype.val (DFunLike.congr_fun hhom u)
end EndoDigraph

/-- Action of a `NatCatHom C D` on hom-sets `nObj C m ⟶ nObj C n`. -/
@[expose] def NatCatHom.mapObj {C : Type v} {D : Type w} [NatCat C] [NatCat D] (f : NatCatHom C D)
    {m n : ℕ} (g : nObj C m ⟶ nObj C n) : nObj D m ⟶ nObj D n :=
  ⟨f g.1, (f.map_dom g.1).trans g.2.1, (f.map_cod g.1).trans g.2.2⟩

@[simp] theorem NatCatHom.mapObj_id {C : Type v} {D : Type w} [NatCat C] [NatCat D]
    (f : NatCatHom C D) (m : ℕ) : f.mapObj (𝟙 (nObj C m)) = 𝟙 (nObj D m) :=
  Subtype.ext (f.map_idMor m)

@[simp] theorem NatCatHom.mapObj_comp {C : Type v} {D : Type w} [NatCat C] [NatCat D]
    (f : NatCatHom C D) {m k n : ℕ} (g : nObj C m ⟶ nObj C k) (h : nObj C k ⟶ nObj C n) :
    f.mapObj (g ≫ h) = f.mapObj g ≫ f.mapObj h :=
  Subtype.ext (f.map_comp _)

@[simp] theorem NatCatHom.mapObj_eqToHom {C : Type v} {D : Type w} [NatCat C] [NatCat D]
    (f : NatCatHom C D) {m n : ℕ} (h : m = n) :
    f.mapObj (eqToHom (congrArg (nObj C) h)) = eqToHom (congrArg (nObj D) h) := by
  subst h; exact f.mapObj_id m

section CategoryPresentationProof
variable {X : ℕ → Type u}

/-- Embed an element of `EndMonoid Q n` as an endomorphism of `nObj Q n`. -/
@[expose] def endToHom {Q : Type v} [NatCat Q] {n : ℕ} (a : NatCat.EndMonoid Q n) :
    nObj Q n ⟶ nObj Q n := a

@[simp] theorem endToHom_one {Q : Type v} [NatCat Q] (n : ℕ) :
    endToHom (1 : NatCat.EndMonoid Q n) = 𝟙 (nObj Q n) := rfl

@[simp] theorem endToHom_mul {Q : Type v} [NatCat Q] {n : ℕ} (a b : NatCat.EndMonoid Q n) :
    endToHom (a * b) = endToHom a ≫ endToHom b := rfl

/-- Upward step morphism `m → N` for `m ≤ N` in `NatCatObj Q` by direct recursion on `N`. -/
@[expose] def objLamTo {Q : Type v} [NatCat Q] (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (m : ℕ) :
    ∀ {N : ℕ}, m ≤ N → (nObj Q m ⟶ nObj Q N)
  | 0, hm => eqToHom (congrArg (nObj Q) (Nat.eq_zero_of_le_zero hm))
  | N + 1, _ =>
    if h : m ≤ N then objLamTo qlam m h ≫ qlam N
    else eqToHom (congrArg (nObj Q) (by omega))

/-- Downward step morphism `N → n` for `n ≤ N` in `NatCatObj Q` by direct recursion on `N`. -/
@[expose] def objRhoTo {Q : Type v} [NatCat Q] (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n) (n : ℕ) :
    ∀ {N : ℕ}, n ≤ N → (nObj Q N ⟶ nObj Q n)
  | 0, hn => eqToHom (congrArg (nObj Q) (Nat.eq_zero_of_le_zero hn).symm)
  | N + 1, _ =>
    if h : n ≤ N then qrho N ≫ objRhoTo qrho n h
    else eqToHom (congrArg (nObj Q) (by omega))

@[simp] theorem objLamTo_self {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (m : ℕ) (hm : m ≤ m) :
    objLamTo qlam m hm = 𝟙 (nObj Q m) := by
  cases m with
  | zero => rfl
  | succ m => simp [objLamTo, Nat.not_succ_le_self]

@[simp] theorem objRhoTo_self {Q : Type v} [NatCat Q]
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n) (n : ℕ) (hn : n ≤ n) :
    objRhoTo qrho n hn = 𝟙 (nObj Q n) := by
  cases n with
  | zero => rfl
  | succ n => simp [objRhoTo, Nat.not_succ_le_self]

theorem objLamTo_succ {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) {m N : ℕ} (hm : m ≤ N) (hm' : m ≤ N + 1) :
    objLamTo qlam m hm' = objLamTo qlam m hm ≫ qlam N := by
  simp [objLamTo, hm]

theorem objRhoTo_succ {Q : Type v} [NatCat Q]
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n) {n N : ℕ} (hn : n ≤ N) (hn' : n ≤ N + 1) :
    objRhoTo qrho n hn' = qrho N ≫ objRhoTo qrho n hn := by
  simp [objRhoTo, hn]

theorem objLamTo_comp_objRhoTo {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n)) {m N : ℕ} (hm : m ≤ N) :
    objLamTo qlam m hm ≫ objRhoTo qrho m hm = 𝟙 (nObj Q m) := by
  induction N with
  | zero =>
    cases Nat.eq_zero_of_le_zero hm
    simp [objLamTo, objRhoTo]
  | succ N ih =>
    by_cases h : m ≤ N
    · simp only [objLamTo, objRhoTo, h, ↓reduceDIte, Category.assoc]
      rw [← Category.assoc (qlam N) (qrho N), hlr N, Category.id_comp, ih h]
    · have hmN : m = N + 1 := by omega
      subst hmN; simp

theorem objRhoTo_comp_rho {Q : Type v} [NatCat Q]
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n) {k N : ℕ} (hn : k + 1 ≤ N) (hk : k ≤ N) :
    objRhoTo qrho (k + 1) hn ≫ qrho k = objRhoTo qrho k hk := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : k + 1 ≤ N
    · have hk' : k ≤ N := Nat.le_of_succ_le h
      simp [objRhoTo, h, hk', Category.assoc, ih h hk']
    · have hkN : k = N := by omega
      subst hkN
      simp [objRhoTo, Nat.not_succ_le_self]

theorem mapObj_objLamTo {Q D : Type*} [NatCat Q] [NatCat D] (f : NatCatHom Q D)
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) {m N : ℕ} (hm : m ≤ N) :
    f.mapObj (objLamTo qlam m hm) = objLamTo (fun n ↦ f.mapObj (qlam n)) m hm := by
  induction N with
  | zero =>
    cases Nat.eq_zero_of_le_zero hm
    exact f.mapObj_id 0
  | succ N ih =>
    by_cases h : m ≤ N
    · simp [objLamTo, h, ih h]
    · have hmN : m = N + 1 := by omega
      subst hmN; simp [objLamTo, Nat.not_succ_le_self]

theorem mapObj_objRhoTo {Q D : Type*} [NatCat Q] [NatCat D] (f : NatCatHom Q D)
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n) {n N : ℕ} (hn : n ≤ N) :
    f.mapObj (objRhoTo qrho n hn) = objRhoTo (fun k ↦ f.mapObj (qrho k)) n hn := by
  induction N with
  | zero =>
    cases Nat.eq_zero_of_le_zero hn
    exact f.mapObj_id 0
  | succ N ih =>
    by_cases h : n ≤ N
    · simp [objRhoTo, h, ih h]
    · have hnN : n = N + 1 := by omega
      subst hnN; simp [objRhoTo, Nat.not_succ_le_self]

theorem obj_shift_lam {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1))
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)))
    (n : ℕ) (v : FreeMonoid (X n)) :
    endToHom (qemb n v) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (FreeMonoid.lift (shift n) v)) := by
  induction v using FreeMonoid.inductionOn' with
  | one => simp [map_one]
  | of_mul x v ih =>
    simp only [map_mul, FreeMonoid.lift_eval_of, endToHom_mul, Category.assoc]
    rw [ih, ← Category.assoc (endToHom _), hcomm n x, Category.assoc]

theorem obj_shift_rho {Q : Type v} [NatCat Q]
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm : ∀ n (x : X n), qrho n ≫ endToHom (qemb n (.of x)) =
      endToHom (qemb (n + 1) (shift n x)) ≫ qrho n)
    (n : ℕ) (v : FreeMonoid (X n)) :
    qrho n ≫ endToHom (qemb n v) =
      endToHom (qemb (n + 1) (FreeMonoid.lift (shift n) v)) ≫ qrho n := by
  induction v using FreeMonoid.inductionOn' with
  | one => simp [map_one]
  | of_mul x v ih =>
    simp only [map_mul, FreeMonoid.lift_eval_of, endToHom_mul]
    rw [← Category.assoc, hcomm n x, Category.assoc, ih, Category.assoc]

theorem obj_shift_rhoTo {Q : Type v} [NatCat Q]
    (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm : ∀ n (x : X n), qrho n ≫ endToHom (qemb n (.of x)) =
      endToHom (qemb (n + 1) (shift n x)) ≫ qrho n)
    {k N : ℕ} (hk : k ≤ N) (v : FreeMonoid (X k)) :
    ∃ v' : FreeMonoid (X N),
      objRhoTo qrho k hk ≫ endToHom (qemb k v) =
        endToHom (qemb N v') ≫ objRhoTo qrho k hk := by
  induction N with
  | zero =>
    cases Nat.eq_zero_of_le_zero hk
    exact ⟨v, by simp⟩
  | succ N ih =>
    by_cases h : k ≤ N
    · obtain ⟨v₀, hv₀⟩ := ih h
      refine ⟨FreeMonoid.lift (shift N) v₀, ?_⟩
      simp only [objRhoTo, h, ↓reduceDIte, Category.assoc]
      rw [hv₀, ← Category.assoc (qrho N), obj_shift_rho qrho qemb shift hcomm N v₀, Category.assoc]
    · have hkN : k = N + 1 := by omega
      subst hkN
      exact ⟨v, by simp⟩

/-- Normal form `objLamTo hm ≫ endToHom (qemb N u) ≫ objRhoTo hn : nObj Q m ⟶ nObj Q n`. -/
@[expose] def objNF {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (u : FreeMonoid (X N)) : nObj Q m ⟶ nObj Q n :=
  objLamTo qlam m hm ≫ endToHom (qemb N u) ≫ objRhoTo qrho n hn

theorem objNF_raise_step {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n))
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm_lam : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)))
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (u : FreeMonoid (X N)) :
    objNF qlam qrho qemb hm hn u =
      objNF qlam qrho qemb (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn)
        (FreeMonoid.lift (shift N) u) := by
  unfold objNF
  rw [objLamTo_succ qlam hm, objRhoTo_succ qrho hn, Category.assoc,
    ← Category.assoc (qlam N), ← obj_shift_lam qlam qemb shift hcomm_lam N u,
    Category.assoc (endToHom (qemb N u)), ← Category.assoc (qlam N) (qrho N),
    hlr N, Category.id_comp]

theorem objNF_lower_step {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n))
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (w : ∀ n, FreeMonoid (X (n + 1)))
    (hrl : ∀ n, qrho n ≫ qlam n = endToHom (qemb (n + 1) (w n)))
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm_lam : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)))
    (hA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      qemb (n + 1) (w n * u * w n) = qemb (n + 1) (w n * FreeMonoid.lift (shift n) v * w n))
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (u : FreeMonoid (X (N + 1))) :
    ∃ v : FreeMonoid (X N),
      objNF qlam qrho qemb (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn) u =
      objNF qlam qrho qemb hm hn v := by
  have hlam_w : qlam N ≫ endToHom (qemb (N + 1) (w N)) = qlam N := by
    rw [← hrl N, ← Category.assoc, hlr N, Category.id_comp]
  have hrho_w : endToHom (qemb (N + 1) (w N)) ≫ qrho N = qrho N := by
    rw [← hrl N, Category.assoc, hlr N, Category.comp_id]
  have key : ∀ z : FreeMonoid (X (N + 1)),
      objNF qlam qrho qemb (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn) (w N * z * w N) =
      objNF qlam qrho qemb (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn) z := fun z ↦ by
    unfold objNF
    simp only [objLamTo_succ qlam hm, objRhoTo_succ qrho hn, map_mul, endToHom_mul, Category.assoc]
    rw [← Category.assoc (qlam N) (endToHom (qemb (N + 1) (w N))), hlam_w,
      ← Category.assoc (endToHom (qemb (N + 1) (w N))) (qrho N), hrho_w]
  obtain ⟨v, hv⟩ := hA8 N u
  refine ⟨v, ?_⟩
  rw [← key u, objNF, hv, ← objNF, key (FreeMonoid.lift (shift N) v),
    ← objNF_raise_step qlam qrho hlr qemb shift hcomm_lam hm hn v]

theorem objNF_lower_to_max {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n))
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (w : ∀ n, FreeMonoid (X (n + 1)))
    (hrl : ∀ n, qrho n ≫ qlam n = endToHom (qemb (n + 1) (w n)))
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm_lam : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)))
    (hA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      qemb (n + 1) (w n * u * w n) = qemb (n + 1) (w n * FreeMonoid.lift (shift n) v * w n))
    {m n : ℕ} :
    ∀ {N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (u : FreeMonoid (X N)),
      ∃ v : FreeMonoid (X (max m n)),
        objNF qlam qrho qemb hm hn u =
        objNF qlam qrho qemb (Nat.le_max_left m n) (Nat.le_max_right m n) v := by
  intro N hm hn u
  rcases Nat.exists_eq_add_of_le (max_le hm hn) with ⟨d, hd⟩
  induction d generalizing N u with
  | zero => subst hd; exact ⟨u, rfl⟩
  | succ d ih =>
    have hN : N = (max m n + d) + 1 := by omega
    subst hN
    have hm' : m ≤ max m n + d := Nat.le_trans (Nat.le_max_left m n) (Nat.le_add_right _ _)
    have hn' : n ≤ max m n + d := Nat.le_trans (Nat.le_max_right m n) (Nat.le_add_right _ _)
    obtain ⟨u', hu'⟩ := objNF_lower_step qlam qrho hlr qemb w hrl shift hcomm_lam hA8 hm' hn' u
    obtain ⟨v, hv⟩ := ih hm' hn' u' rfl
    exact ⟨v, hu'.trans hv⟩

/-- View a path in `FreeNatPath` as a morphism in `NatCatObj (FreeNatCat ...)`. -/
@[expose] def endoPathHom {m n : ℕ} (p : FreeNatPath (endoSrc (X := X)) endoTgt m n) :
    nObj (FreeNatCat (endoSrc (X := X)) endoTgt) m ⟶ nObj _ n := ⟨⟨m, n, p⟩, rfl, rfl⟩

/-- Generator `λ_k` viewed as a morphism `nObj _ k ⟶ nObj _ (k + 1)`. -/
@[expose] def endoLamHom (k : ℕ) :
    nObj (FreeNatCat (endoSrc (X := X)) endoTgt) k ⟶ nObj _ (k + 1) := ⟨endoLam k, rfl, rfl⟩

/-- Generator `ρ_k` viewed as a morphism `nObj _ (k + 1) ⟶ nObj _ k`. -/
@[expose] def endoRhoHom (k : ℕ) :
    nObj (FreeNatCat (endoSrc (X := X)) endoTgt) (k + 1) ⟶ nObj _ k := ⟨endoRho k, rfl, rfl⟩

/-- Generator `x ∈ X_k` viewed as an endomorphism `nObj _ k ⟶ nObj _ k`. -/
@[expose] def endoGenHom (k : ℕ) (x : X k) :
    nObj (FreeNatCat (endoSrc (X := X)) endoTgt) k ⟶ nObj _ k := ⟨endoGen k x, rfl, rfl⟩

theorem obj_every_path_in_NF {Q : Type v} [NatCat Q]
    (qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1)) (qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n)
    (hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n))
    (qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n)
    (w : ∀ n, FreeMonoid (X (n + 1)))
    (hrl : ∀ n, qrho n ≫ qlam n = endToHom (qemb (n + 1) (w n)))
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hcomm_lam : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)))
    (hcomm_rho : ∀ n (x : X n), qrho n ≫ endToHom (qemb n (.of x)) =
      endToHom (qemb (n + 1) (shift n x)) ≫ qrho n)
    (hA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      qemb (n + 1) (w n * u * w n) = qemb (n + 1) (w n * FreeMonoid.lift (shift n) v * w n))
    (π : NatCatHom (FreeNatCat (endoSrc (X := X)) endoTgt) Q)
    (hπ_lam : ∀ k, π.mapObj (endoLamHom k) = qlam k)
    (hπ_rho : ∀ k, π.mapObj (endoRhoHom k) = qrho k)
    (hπ_gen : ∀ k (x : X k), π.mapObj (endoGenHom k x) = endToHom (qemb k (.of x)))
    {m n : ℕ} (p : FreeNatPath (endoSrc (X := X)) endoTgt m n) :
    ∃ v : FreeMonoid (X (max m n)),
      π.mapObj (endoPathHom p) =
        objNF qlam qrho qemb (Nat.le_max_left m n) (Nat.le_max_right m n) v := by
  have raw : ∃ (N : ℕ) (hm : m ≤ N) (hn : n ≤ N) (u : FreeMonoid (X N)),
      π.mapObj (endoPathHom p) = objNF qlam qrho qemb hm hn u := by
    induction p with
    | nil =>
      refine ⟨m, Nat.le_refl m, Nat.le_refl m, 1, ?_⟩
      unfold objNF
      simp only [map_one, endToHom_one, objLamTo_self, objRhoTo_self, Category.id_comp]
      exact π.mapObj_id m
    | cons e q ih =>
      obtain ⟨N, hm, hn, u, hu⟩ := ih
      rcases e with ⟨k, (_ | _)⟩ | ⟨k, x⟩
      · dsimp only [endoSrc, endoTgt] at q hn hu ⊢
        have hsplit : endoPathHom (.cons (.inl (k, false)) q) =
            endoPathHom q ≫ endoRhoHom k := rfl
        rw [hsplit, π.mapObj_comp, hu, hπ_rho k]
        exact ⟨N, hm, Nat.le_of_succ_le hn, u, by
          unfold objNF; rw [Category.assoc, Category.assoc, objRhoTo_comp_rho qrho hn]⟩
      · dsimp only [endoSrc, endoTgt] at q hn hu ⊢
        have hsplit : endoPathHom (.cons (.inl (k, true)) q) =
            endoPathHom q ≫ endoLamHom k := rfl
        rw [hsplit, π.mapObj_comp, hu, hπ_lam k,
          objNF_raise_step qlam qrho hlr qemb shift hcomm_lam hm hn u]
        have hk1 : k + 1 ≤ N + 1 := Nat.succ_le_succ hn
        obtain ⟨v', hv'⟩ := obj_shift_rhoTo qrho qemb shift hcomm_rho hk1 (w k)
        refine ⟨N + 1, Nat.le_succ_of_le hm, hk1, FreeMonoid.lift (shift N) u * v', ?_⟩
        unfold objNF
        rw [← objRhoTo_comp_rho qrho hk1 (Nat.le_succ_of_le hn), Category.assoc, Category.assoc,
          Category.assoc, hrl k, hv', map_mul, endToHom_mul, Category.assoc]
      · dsimp only [endoSrc, endoTgt] at q hn hu ⊢
        have hsplit : endoPathHom (.cons (.inr ⟨k, x⟩) q) =
            endoPathHom q ≫ endoGenHom k x := rfl
        rw [hsplit, π.mapObj_comp, hu, hπ_gen k x]
        obtain ⟨v', hv'⟩ := obj_shift_rhoTo qrho qemb shift hcomm_rho hn (.of x)
        refine ⟨N, hm, hn, u * v', ?_⟩
        unfold objNF
        rw [Category.assoc, Category.assoc, hv', map_mul, endToHom_mul, Category.assoc]
  obtain ⟨N, hm, hn, u, hu⟩ := raw
  obtain ⟨v, hv⟩ := objNF_lower_to_max qlam qrho hlr qemb w hrl shift hcomm_lam hA8 hm hn u
  exact ⟨v, hu.trans hv⟩

/-- East's category presentation theorem: given section-retraction pairs `(lam n, rho n)`
`(A2)`, presentations `Mon⟨X n : R n⟩` of `EndMonoid C n` `(A3)`, and a relation set `Ω`
satisfying `(A4)`–`(A8)`, the category `C` has presentation `Cat⟨Γ : Ω⟩` via `endoLift`. -/
theorem hasNatCatPresentation_of_endomorphism {C : Type v} [NatCat C]
    (lam rho : ℕ → C) (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (hA2 : ∀ n, NatCat.comp (lam n) (rho n) ((hlc n).trans (hrd n).symm) = NatCat.idMor n)
    (R : ∀ n, Set (FreeMonoid (X n) × FreeMonoid (X n)))
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n)
    (hA3 : ∀ n, HasMonoidPresentation (R n) (φ_end n))
    (Ω : Set (FreeNatCat (endoSrc (X := X)) endoTgt × FreeNatCat (endoSrc (X := X)) endoTgt))
    (hA4 : ∀ p ∈ Ω, endoLift lam rho hld hlc hrd hrc φ_end p.1 =
      endoLift lam rho hld hlc hrd hrc φ_end p.2)
    (w : ∀ n, FreeMonoid (X (n + 1)))
    (hA5_lr : ∀ n, (NatCat.comp (endoLam n) (endoRho n) rfl, NatCat.idMor n) ∈ Ω)
    (hA5_rl : ∀ n, (NatCat.comp (endoRho n) (endoLam n) rfl, embedWord (n + 1) (w n)) ∈ Ω)
    (hA6 : ∀ n, ∀ p ∈ R n, (embedWord n p.1, embedWord n p.2) ∈ Ω)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hA7_lam : ∀ n (x : X n),
      (NatCat.comp (endoGen n x) (endoLam n) rfl,
        NatCat.comp (endoLam n) (embedWord (n + 1) (shift n x)) (by simp)) ∈ Ω)
    (hA7_rho : ∀ n (x : X n),
      (NatCat.comp (endoRho n) (endoGen n x) rfl,
        NatCat.comp (embedWord (n + 1) (shift n x)) (endoRho n) (by simp)) ∈ Ω)
    (hA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      natCatConGen Ω (embedWord (n + 1) (w n * u * w n))
        (embedWord (n + 1) (w n * FreeMonoid.lift (shift n) v * w n))) :
    HasNatCatPresentation (endoSrc (X := X)) endoTgt Ω
      (endoLift lam rho hld hlc hrd hrc φ_end) := by
  let φ := endoLift lam rho hld hlc hrd hrc φ_end
  have hΩ_wf : ∀ p ∈ Ω, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2 :=
    fun p hp ↦ ⟨by rw [← φ.map_dom p.1, ← φ.map_dom p.2, hA4 p hp],
      by rw [← φ.map_cod p.1, ← φ.map_cod p.2, hA4 p hp]⟩
  let hr := natCatConGen_isNatCatCon hΩ_wf
  let Q := NatCatQuotient hr
  let π : NatCatHom (FreeNatCat (endoSrc (X := X)) endoTgt) Q := NatCatQuotient.hom hr
  let desc : NatCatHom Q C := NatCatQuotient.lift hr φ fun _ _ h ↦
    natCatConGen_le φ.ker_isNatCatCon hA4 h
  have hdesc_mapObj : ∀ {m n} (g : nObj _ m ⟶ nObj _ n),
      desc.mapObj (π.mapObj g) = φ.mapObj g := fun _ ↦ Subtype.ext rfl
  let qlam : ∀ n, nObj Q n ⟶ nObj Q (n + 1) := fun n ↦ π.mapObj (endoLamHom n)
  let qrho : ∀ n, nObj Q (n + 1) ⟶ nObj Q n := fun n ↦ π.mapObj (endoRhoHom n)
  let qemb : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid Q n :=
    fun n ↦ (π.toEndMonoidHom n).comp (embedEndMonoid n)
  have hlr : ∀ n, qlam n ≫ qrho n = 𝟙 (nObj Q n) := fun n ↦ Subtype.ext <| by
    change NatCat.comp (π (endoLam n)) (π (endoRho n)) _ = π (NatCat.idMor n)
    rw [← π.map_comp rfl]
    exact NatCatQuotient.sound hr (.of (hA5_lr n))
  have hrl : ∀ n, qrho n ≫ qlam n = endToHom (qemb (n + 1) (w n)) := fun n ↦ Subtype.ext <| by
    change NatCat.comp (π (endoRho n)) (π (endoLam n)) _ = π (embedWord (n + 1) (w n))
    rw [← π.map_comp rfl]
    exact NatCatQuotient.sound hr (.of (hA5_rl n))
  have hcomm_lam : ∀ n (x : X n), endToHom (qemb n (.of x)) ≫ qlam n =
      qlam n ≫ endToHom (qemb (n + 1) (shift n x)) := fun n x ↦ Subtype.ext <| by
    change NatCat.comp (π (embedWord n (.of x))) (π (endoLam n)) _ =
      NatCat.comp (π (endoLam n)) (π (embedWord (n + 1) (shift n x))) _
    rw [← π.map_comp (by simp), ← π.map_comp (by simp)]
    have heq : NatCat.comp (embedWord n (.of x)) (endoLam n) (by simp) =
        NatCat.comp (endoGen n x) (endoLam n) rfl :=
      NatCat.comp_congr (embedWord_of n x) rfl _ _
    rw [heq]; exact NatCatQuotient.sound hr (.of (hA7_lam n x))
  have hcomm_rho : ∀ n (x : X n), qrho n ≫ endToHom (qemb n (.of x)) =
      endToHom (qemb (n + 1) (shift n x)) ≫ qrho n := fun n x ↦ Subtype.ext <| by
    change NatCat.comp (π (endoRho n)) (π (embedWord n (.of x))) _ =
      NatCat.comp (π (embedWord (n + 1) (shift n x))) (π (endoRho n)) _
    rw [← π.map_comp (by simp), ← π.map_comp (by simp)]
    have heq : NatCat.comp (endoRho n) (embedWord n (.of x)) (by simp) =
        NatCat.comp (endoRho n) (endoGen n x) rfl :=
      NatCat.comp_congr rfl (embedWord_of n x) _ _
    rw [heq]; exact NatCatQuotient.sound hr (.of (hA7_rho n x))
  have hqA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      qemb (n + 1) (w n * u * w n) = qemb (n + 1) (w n * FreeMonoid.lift (shift n) v * w n) :=
    fun n u ↦ let ⟨v, hv⟩ := hA8 n u; ⟨v, Subtype.ext (NatCatQuotient.sound hr hv)⟩
  have hπ_gen : ∀ k (x : X k), π.mapObj (endoGenHom k x) = endToHom (qemb k (.of x)) :=
    fun k x ↦ Subtype.ext (congrArg π (embedWord_of k x).symm)
  let clam : ∀ n, nObj C n ⟶ nObj C (n + 1) := fun n ↦ ⟨lam n, hld n, hlc n⟩
  let crho : ∀ n, nObj C (n + 1) ⟶ nObj C n := fun n ↦ ⟨rho n, hrd n, hrc n⟩
  have hdesc_lam : (fun n ↦ desc.mapObj (qlam n)) = clam :=
    funext fun n ↦ Subtype.ext (endoLift_lam lam rho hld hlc hrd hrc φ_end n)
  have hdesc_rho : (fun n ↦ desc.mapObj (qrho n)) = crho :=
    funext fun n ↦ Subtype.ext (endoLift_rho lam rho hld hlc hrd hrc φ_end n)
  have hclr : ∀ n, clam n ≫ crho n = 𝟙 (nObj C n) := fun n ↦ Subtype.ext (hA2 n)
  have hdesc_emb : ∀ (M : ℕ) (v : FreeMonoid (X M)),
      desc.mapObj (endToHom (qemb M v)) = endToHom (φ_end M v) :=
    fun M v ↦ Subtype.ext (endoLift_embedWord lam rho hld hlc hrd hrc φ_end M v)
  have hdesc_NF : ∀ {m n : ℕ} (v : FreeMonoid (X (max m n))),
      desc.mapObj (objNF qlam qrho qemb (Nat.le_max_left m n) (Nat.le_max_right m n) v) =
        objNF clam crho φ_end (Nat.le_max_left m n) (Nat.le_max_right m n) v := by
    intro m n v; unfold objNF
    rw [desc.mapObj_comp, desc.mapObj_comp, mapObj_objLamTo, mapObj_objRhoTo,
      hdesc_lam, hdesc_rho, hdesc_emb]
  refine ⟨?_, ?_⟩
  · -- Surjectivity of `φ`
    intro c
    let m := NatCat.dom c; let n := NatCat.cod c; let M := max m n
    let gc : nObj C m ⟶ nObj C n := ⟨c, rfl, rfl⟩
    let sandwiched : nObj C M ⟶ nObj C M :=
      objRhoTo crho m (Nat.le_max_left m n) ≫ gc ≫ objLamTo clam n (Nat.le_max_right m n)
    obtain ⟨v, hv⟩ := (hA3 M).1 ⟨sandwiched.1, sandwiched.2.1, sandwiched.2.2⟩
    have hv_hom : endToHom (φ_end M v) = sandwiched := Subtype.ext (congrArg Subtype.val hv)
    have hc_eq : objNF clam crho φ_end (Nat.le_max_left m n) (Nat.le_max_right m n) v = gc := by
      unfold objNF
      rw [hv_hom]
      dsimp only [sandwiched]
      simp only [Category.assoc]
      rw [objLamTo_comp_objRhoTo clam crho hclr (Nat.le_max_right m n), Category.comp_id,
        ← Category.assoc, objLamTo_comp_objRhoTo clam crho hclr (Nat.le_max_left m n),
        Category.id_comp]
    let p_free := objNF endoLamHom endoRhoHom embedEndMonoid
      (Nat.le_max_left m n) (Nat.le_max_right m n) v
    refine ⟨p_free.1, ?_⟩
    have hp_π : π.mapObj p_free =
        objNF qlam qrho qemb (Nat.le_max_left m n) (Nat.le_max_right m n) v := by
      unfold p_free objNF
      rw [π.mapObj_comp, π.mapObj_comp, mapObj_objLamTo, mapObj_objRhoTo]
      rfl
    have hp_φ : φ.mapObj p_free = gc := by
      rw [← hdesc_mapObj, hp_π, hdesc_NF, hc_eq]
    exact congrArg Subtype.val hp_φ
  · -- Kernel completeness `φ u₁ = φ u₂ ↔ natCatConGen Ω u₁ u₂`
    intro u₁ u₂
    refine ⟨fun hφ ↦ ?_, fun hcon ↦ natCatConGen_le φ.ker_isNatCatCon hA4 hcon⟩
    have hdom : u₁.dom = u₂.dom := by
      change NatCat.dom u₁ = NatCat.dom u₂
      rw [← φ.map_dom u₁, ← φ.map_dom u₂, hφ]
    have hcod : u₁.cod = u₂.cod := by
      change NatCat.cod u₁ = NatCat.cod u₂
      rw [← φ.map_cod u₁, ← φ.map_cod u₂, hφ]
    rcases u₁ with ⟨m, n, p₁⟩; rcases u₂ with ⟨m₂, n₂, p₂⟩
    dsimp at hdom hcod; subst hdom hcod
    obtain ⟨v₁, hv₁⟩ := obj_every_path_in_NF qlam qrho hlr qemb w hrl shift hcomm_lam hcomm_rho
      hqA8 π (fun _ ↦ rfl) (fun _ ↦ rfl) hπ_gen p₁
    obtain ⟨v₂, hv₂⟩ := obj_every_path_in_NF qlam qrho hlr qemb w hrl shift hcomm_lam hcomm_rho
      hqA8 π (fun _ ↦ rfl) (fun _ ↦ rfl) hπ_gen p₂
    have hNF_eq : objNF clam crho φ_end (Nat.le_max_left m n) (Nat.le_max_right m n) v₁ =
        objNF clam crho φ_end (Nat.le_max_left m n) (Nat.le_max_right m n) v₂ := by
      rw [← hdesc_NF, ← hdesc_NF, ← hv₁, ← hv₂, hdesc_mapObj, hdesc_mapObj]
      exact Subtype.ext hφ
    let M := max m n
    let hm : m ≤ M := Nat.le_max_left m n
    let hn : n ≤ M := Nat.le_max_right m n
    let eL := objRhoTo qrho m hm ≫ objLamTo qlam m hm
    let eR := objRhoTo qrho n hn ≫ objLamTo qlam n hn
    have heL_desc : desc.mapObj eL = objRhoTo crho m hm ≫ objLamTo clam m hm := by
      simp only [eL, desc.mapObj_comp, mapObj_objRhoTo, mapObj_objLamTo, hdesc_lam, hdesc_rho]
    have heR_desc : desc.mapObj eR = objRhoTo crho n hn ≫ objLamTo clam n hn := by
      simp only [eR, desc.mapObj_comp, mapObj_objRhoTo, mapObj_objLamTo, hdesc_lam, hdesc_rho]
    have hmid_c :
        (objRhoTo crho m hm ≫ objLamTo clam m hm) ≫ endToHom (φ_end M v₁) ≫
          (objRhoTo crho n hn ≫ objLamTo clam n hn) =
        (objRhoTo crho m hm ≫ objLamTo clam m hm) ≫ endToHom (φ_end M v₂) ≫
          (objRhoTo crho n hn ≫ objLamTo clam n hn) := by
      have hsand := congrArg (fun g ↦ objRhoTo crho m hm ≫ g ≫ objLamTo clam n hn) hNF_eq
      dsimp only [objNF] at hsand
      simpa only [Category.assoc] using hsand
    have q_end_surj : ∀ g : nObj Q M ⟶ nObj Q M, ∃ u : FreeMonoid (X M),
        g = endToHom (qemb M u) := fun ⟨q, hqd, hqc⟩ ↦ by
      induction q using NatCatQuotient.ind with | _ a =>
      have had : a.dom = M := hqd
      have hac : a.cod = M := hqc
      rcases a with ⟨ad, ac, ap⟩
      dsimp at had hac; subst had hac
      obtain ⟨u, hu⟩ := obj_every_path_in_NF qlam qrho hlr qemb w hrl shift hcomm_lam hcomm_rho
        hqA8 π (fun _ ↦ rfl) (fun _ ↦ rfl) hπ_gen ap
      have hMM : max M M = M := max_self M
      revert hu; unfold objNF
      generalize (Nat.le_max_left M M) = h1, (Nat.le_max_right M M) = h2
      revert u h1 h2; rw [hMM]; intro u h1 h2 hu
      refine ⟨u, ?_⟩
      change π.mapObj (endoPathHom ap) = endToHom (qemb M u)
      simpa only [objLamTo_self, objRhoTo_self, Category.id_comp, Category.comp_id] using hu
    obtain ⟨uL, huL⟩ := q_end_surj eL
    obtain ⟨uR, huR⟩ := q_end_surj eR
    have huL_c : objRhoTo crho m hm ≫ objLamTo clam m hm = endToHom (φ_end M uL) := by
      rw [← heL_desc, huL, hdesc_emb]
    have huR_c : objRhoTo crho n hn ≫ objLamTo clam n hn = endToHom (φ_end M uR) := by
      rw [← heR_desc, huR, hdesc_emb]
    have hφ_mul : φ_end M (uL * v₁ * uR) = φ_end M (uL * v₂ * uR) := by
      apply NatCat.EndMonoid.ext
      have h1 : endToHom (φ_end M (uL * v₁ * uR)) = endToHom (φ_end M (uL * v₂ * uR)) := by
        simp only [map_mul, endToHom_mul, Category.assoc]
        rw [← huL_c, ← huR_c]
        simpa only [Category.assoc] using hmid_c
      exact congrArg Subtype.val h1
    have hcon : conGen (fun a b ↦ (a, b) ∈ R M) (uL * v₁ * uR) (uL * v₂ * uR) :=
      ((hA3 M).2 _ _).mp hφ_mul
    have hq_mul : qemb M (uL * v₁ * uR) = qemb M (uL * v₂ * uR) := by
      have hle : conGen (fun a b ↦ (a, b) ∈ R M) ≤ Con.ker (qemb M) :=
        Con.conGen_le.2 fun a b hab ↦ NatCat.EndMonoid.ext <|
          NatCatQuotient.sound hr (.of (hA6 M (a, b) hab))
      exact hle hcon
    have hq_hom : eL ≫ endToHom (qemb M v₁) ≫ eR = eL ≫ endToHom (qemb M v₂) ≫ eR := by
      rw [huL, huR]
      simpa only [map_mul, endToHom_mul, Category.assoc] using congrArg endToHom hq_mul
    have hqNF_eq : objNF qlam qrho qemb hm hn v₁ = objNF qlam qrho qemb hm hn v₂ := by
      have hcollapse : ∀ v : FreeMonoid (X M),
          objLamTo qlam m hm ≫ (eL ≫ endToHom (qemb M v) ≫ eR) ≫ objRhoTo qrho n hn =
            objNF qlam qrho qemb hm hn v := fun v ↦ by
        dsimp only [eL, eR, objNF]
        simp only [Category.assoc]
        rw [objLamTo_comp_objRhoTo qlam qrho hlr hn, Category.comp_id,
          ← Category.assoc (objLamTo qlam m hm) (objRhoTo qrho m hm),
          objLamTo_comp_objRhoTo qlam qrho hlr hm, Category.id_comp]
      rw [← hcollapse v₁, hq_hom, hcollapse v₂]
    have hπ_eq : π.mapObj (endoPathHom p₁) = π.mapObj (endoPathHom p₂) :=
      hv₁.trans (hqNF_eq.trans hv₂.symm)
    exact (NatCatQuotient.eq_iff hr).mp (congrArg Subtype.val hπ_eq)

end CategoryPresentationProof

section TensorConversionTheorem

/-- Elementary whiskered generator `x_{m,n} = ι_m ⊕ x ⊕ ι_n` in `FreeStrictTensorCat Δ` (`(A11)`).
-/
@[expose] noncomputable def whiskerTensorEdge {Δ : Type u} {dSrc dTgt : Δ → ℕ} (x : Δ) (m n : ℕ) :
    FreeStrictTensorCat dSrc dTgt :=
  StrictNatTensorCat.tensor
    (StrictNatTensorCat.tensor (NatCat.idMor m) (FreeStrictTensorCat.of x)) (NatCat.idMor n)

/-- Defining equation for `whiskerTensorEdge`. -/
theorem whiskerTensorEdge_def {Δ : Type u} {dSrc dTgt : Δ → ℕ} (x : Δ) (m n : ℕ) :
    whiskerTensorEdge (dSrc := dSrc) (dTgt := dTgt) x m n =
      StrictNatTensorCat.tensor
        (StrictNatTensorCat.tensor (NatCat.idMor m) (FreeStrictTensorCat.of x))
        (NatCat.idMor n) := rfl

@[simp] theorem dom_whiskerTensorEdge {Δ : Type u} {dSrc dTgt : Δ → ℕ} (x : Δ) (m n : ℕ) :
    NatCat.dom (whiskerTensorEdge (dSrc := dSrc) (dTgt := dTgt) x m n) = m + dSrc x + n := by
  simp [whiskerTensorEdge]

@[simp] theorem cod_whiskerTensorEdge {Δ : Type u} {dSrc dTgt : Δ → ℕ} (x : Δ) (m n : ℕ) :
    NatCat.cod (whiskerTensorEdge (dSrc := dSrc) (dTgt := dTgt) x m n) = m + dTgt x + n := by
  simp [whiskerTensorEdge]

/-- East's general tensor category presentation conversion theorem: converts any category
presentation `Cat⟨Γ : Ω⟩` of a strict tensor category `C` into a strict tensor presentation
`TCat⟨Δ : Ξ⟩` under assumptions `(A9)`–`(A12)`. -/
theorem hasTensorCatPresentation_of_natCatPresentation
    {Γ : Type u} {Δ : Type v} {C : Type w} [StrictNatTensorCat C]
    {gSrc gTgt : Γ → ℕ} {Ω : Set (FreeNatCat gSrc gTgt × FreeNatCat gSrc gTgt)}
    {φ : NatCatHom (FreeNatCat gSrc gTgt) C}
    (hφ : HasNatCatPresentation gSrc gTgt Ω φ)
    {dSrc dTgt : Δ → ℕ}
    {Ξ : Set (FreeStrictTensorCat dSrc dTgt × FreeStrictTensorCat dSrc dTgt)}
    {Φ : StrictNatTensorHom (FreeStrictTensorCat dSrc dTgt) C}
    (hA9 : ∀ p ∈ Ξ, Φ p.1 = Φ p.2)
    (hatEdge : Γ → FreeStrictTensorCat dSrc dTgt)
    (hA10 : ∀ x : Γ, Φ (hatEdge x) = φ (FreeNatCat.of x))
    (hA11 : ∀ (x : Δ) (m n : ℕ), ∃ w : FreeNatCat gSrc gTgt,
      tensorConGen Ξ (whiskerTensorEdge x m n)
        (FreeNatCat.lift hatEdge
          (fun y ↦ by rw [← Φ.map_dom, hA10, φ.map_dom, FreeNatCat.dom_of])
          (fun y ↦ by rw [← Φ.map_cod, hA10, φ.map_cod, FreeNatCat.cod_of]) w))
    (hA12 : ∀ p ∈ Ω, tensorConGen Ξ
      (FreeNatCat.lift hatEdge
        (fun y ↦ by rw [← Φ.map_dom, hA10, φ.map_dom, FreeNatCat.dom_of])
        (fun y ↦ by rw [← Φ.map_cod, hA10, φ.map_cod, FreeNatCat.cod_of]) p.1)
      (FreeNatCat.lift hatEdge
        (fun y ↦ by rw [← Φ.map_dom, hA10, φ.map_dom, FreeNatCat.dom_of])
        (fun y ↦ by rw [← Φ.map_cod, hA10, φ.map_cod, FreeNatCat.cod_of]) p.2)) :
    HasTensorCatPresentation dSrc dTgt Ξ Φ := by
  let hat : NatCatHom (FreeNatCat gSrc gTgt) (FreeStrictTensorCat dSrc dTgt) :=
    FreeNatCat.lift hatEdge
      (fun y ↦ by rw [← Φ.map_dom, hA10, φ.map_dom, FreeNatCat.dom_of])
      (fun y ↦ by rw [← Φ.map_cod, hA10, φ.map_cod, FreeNatCat.cod_of])
  have hΦ_hat : Φ.toNatCatHom.comp hat = φ := by
    symm
    refine (FreeNatCat.lift_unique (fun x ↦ φ (FreeNatCat.of x))
      (fun x ↦ by simp) (fun x ↦ by simp) φ (fun _ ↦ rfl)).trans ?_
    symm
    exact FreeNatCat.lift_unique _ _ _ (Φ.toNatCatHom.comp hat) fun x ↦ by
      change Φ (hat (FreeNatCat.of x)) = φ (FreeNatCat.of x)
      simp only [hat, FreeNatCat.lift_of, hA10]
  have hΦ_hat_apply : ∀ w : FreeNatCat gSrc gTgt, Φ (hat w) = φ w :=
    fun w ↦ DFunLike.congr_fun hΦ_hat w
  have hΞ_wf : ∀ p ∈ Ξ, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2 :=
    fun p hp ↦ ⟨by rw [← Φ.map_dom p.1, ← Φ.map_dom p.2, hA9 p hp],
      by rw [← Φ.map_cod p.1, ← Φ.map_cod p.2, hA9 p hp]⟩
  let hr := tensorConGen_isStrictNatTensorCon hΞ_wf
  let Q := StrictNatTensorQuotient hr
  let π : StrictNatTensorHom (FreeStrictTensorCat dSrc dTgt) Q := StrictNatTensorQuotient.hom hr
  -- Show `π.toNatCatHom.comp hat` is surjective onto `Q` by `term_induction`!
  have hhat_surj : ∀ t : FreeStrictTensorCat dSrc dTgt,
      ∃ w : FreeNatCat gSrc gTgt, π t = π (hat w) := by
    suffices hwhisk : ∀ (t : FreeStrictTensorCat dSrc dTgt) (m n : ℕ),
        ∃ w : FreeNatCat gSrc gTgt,
          π (StrictNatTensorCat.tensor (StrictNatTensorCat.tensor (NatCat.idMor m) t)
            (NatCat.idMor n)) = π (hat w) by
      intro t
      obtain ⟨w, hw⟩ := hwhisk t 0 0
      refine ⟨w, ?_⟩
      simpa only [StrictNatTensorCat.idMor_zero_tensor, StrictNatTensorCat.tensor_idMor_zero]
        using hw
    intro t
    induction t using FreeStrictTensorCat.term_induction with
    | idMor k =>
      intro m n
      refine ⟨NatCat.idMor (m + k + n), ?_⟩
      simp [hat.map_idMor, π.map_idMor]
    | of x =>
      intro m n
      obtain ⟨w, hw⟩ := hA11 x m n
      exact ⟨w, StrictNatTensorQuotient.sound hr hw⟩
    | comp hcd ih₁ ih₂ =>
      rename_i s t
      intro m n
      obtain ⟨w₁, hw₁⟩ := ih₁ m n
      obtain ⟨w₂, hw₂⟩ := ih₂ m n
      have hcomp_eq :
          StrictNatTensorCat.tensor
            (StrictNatTensorCat.tensor (NatCat.idMor m) (NatCat.comp s t hcd)) (NatCat.idMor n) =
          NatCat.comp
            (StrictNatTensorCat.tensor (StrictNatTensorCat.tensor (NatCat.idMor m) s)
              (NatCat.idMor n))
            (StrictNatTensorCat.tensor (StrictNatTensorCat.tensor (NatCat.idMor m) t)
              (NatCat.idMor n))
            (by simp [hcd]) := by
        have hidm : (NatCat.idMor m : FreeStrictTensorCat dSrc dTgt) =
            NatCat.comp (NatCat.idMor m) (NatCat.idMor m) rfl := (NatCat.idMor_comp _).symm
        have hidn : (NatCat.idMor n : FreeStrictTensorCat dSrc dTgt) =
            NatCat.comp (NatCat.idMor n) (NatCat.idMor n) rfl := (NatCat.idMor_comp _).symm
        have h1 : StrictNatTensorCat.tensor (NatCat.idMor m) (NatCat.comp s t hcd) =
            NatCat.comp (StrictNatTensorCat.tensor (NatCat.idMor m) s)
              (StrictNatTensorCat.tensor (NatCat.idMor m) t) (by simp [hcd]) := by
          conv_lhs => rw [hidm]
          exact StrictNatTensorCat.tensor_comp rfl hcd
        rw [h1]
        conv_lhs => rhs; rw [hidn]
        exact StrictNatTensorCat.tensor_comp _ rfl
      have hw_cd : NatCat.cod w₁ = NatCat.dom w₂ := by
        have h1 : NatCat.cod (π (hat w₁)) = NatCat.cod w₁ := by
          rw [π.map_cod, hat.map_cod]
        have h2 : NatCat.dom (π (hat w₂)) = NatCat.dom w₂ := by
          rw [π.map_dom, hat.map_dom]
        rw [← h1, ← h2, ← hw₁, ← hw₂]
        simp [hcd]
      refine ⟨NatCat.comp w₁ w₂ hw_cd, ?_⟩
      rw [hcomp_eq, π.map_comp, hat.map_comp, π.map_comp]
      exact NatCat.comp_congr hw₁ hw₂ _ _
    | tensor s₁ s₂ ih₁ ih₂ =>
      intro m n
      -- `(id_m ⊕ (s₁ ⊕ s₂)) ⊕ id_n`
      -- Write `s₁ ⊕ s₂ = (s₁ ⊕ id_{dom s₂}) ∘ (id_{cod s₁} ⊕ s₂)` via interchange!
      have hsplit_s :
          StrictNatTensorCat.tensor s₁ s₂ =
            NatCat.comp (StrictNatTensorCat.tensor s₁ (NatCat.idMor (NatCat.dom s₂)))
              (StrictNatTensorCat.tensor (NatCat.idMor (NatCat.cod s₁)) s₂) (by simp) := by
        have hs1 : s₁ = NatCat.comp s₁ (NatCat.idMor (NatCat.cod s₁)) (by simp) :=
          (NatCat.comp_idMor s₁).symm
        have hs2 : s₂ = NatCat.comp (NatCat.idMor (NatCat.dom s₂)) s₂ (by simp) :=
          (NatCat.idMor_comp s₂).symm
        conv_lhs => lhs; rw [hs1]
        conv_lhs => rhs; rw [hs2]
        exact StrictNatTensorCat.tensor_comp _ _
      have hlhs :
          StrictNatTensorCat.tensor
            (StrictNatTensorCat.tensor (NatCat.idMor m) (StrictNatTensorCat.tensor s₁ s₂))
            (NatCat.idMor n) =
          NatCat.comp
            (StrictNatTensorCat.tensor (StrictNatTensorCat.tensor (NatCat.idMor m) s₁)
              (NatCat.idMor (NatCat.dom s₂ + n)))
            (StrictNatTensorCat.tensor (StrictNatTensorCat.tensor (NatCat.idMor (m + NatCat.cod s₁))
              s₂) (NatCat.idMor n))
            (by simp [Nat.add_assoc]) := by
        rw [hsplit_s]
        have hidm : (NatCat.idMor m : FreeStrictTensorCat dSrc dTgt) =
            NatCat.comp (NatCat.idMor m) (NatCat.idMor m) rfl := (NatCat.idMor_comp _).symm
        have hidn : (NatCat.idMor n : FreeStrictTensorCat dSrc dTgt) =
            NatCat.comp (NatCat.idMor n) (NatCat.idMor n) rfl := (NatCat.idMor_comp _).symm
        have hstep1 : StrictNatTensorCat.tensor (NatCat.idMor m)
              (NatCat.comp (StrictNatTensorCat.tensor s₁ (NatCat.idMor (NatCat.dom s₂)))
                (StrictNatTensorCat.tensor (NatCat.idMor (NatCat.cod s₁)) s₂) (by simp)) =
            NatCat.comp
              (StrictNatTensorCat.tensor (NatCat.idMor m)
                (StrictNatTensorCat.tensor s₁ (NatCat.idMor (NatCat.dom s₂))))
              (StrictNatTensorCat.tensor (NatCat.idMor m)
                (StrictNatTensorCat.tensor (NatCat.idMor (NatCat.cod s₁)) s₂))
              (by simp) := by
          conv_lhs => lhs; rw [hidm]
          exact StrictNatTensorCat.tensor_comp rfl _
        rw [hstep1]
        conv_lhs => rhs; rw [hidn]
        refine (StrictNatTensorCat.tensor_comp _ rfl).trans (NatCat.comp_congr ?_ ?_ _ _)
        · rw [← StrictNatTensorCat.tensor_assoc,
            StrictNatTensorCat.tensor_assoc _ _ (NatCat.idMor n),
            StrictNatTensorCat.idMor_tensor_idMor]
        · rw [← StrictNatTensorCat.tensor_assoc, StrictNatTensorCat.idMor_tensor_idMor]
      obtain ⟨w₁, hw₁⟩ := ih₁ m (NatCat.dom s₂ + n)
      obtain ⟨w₂, hw₂⟩ := ih₂ (m + NatCat.cod s₁) n
      have hw_cd : NatCat.cod w₁ = NatCat.dom w₂ := by
        have h1 : NatCat.cod (π (hat w₁)) = NatCat.cod w₁ := by rw [π.map_cod, hat.map_cod]
        have h2 : NatCat.dom (π (hat w₂)) = NatCat.dom w₂ := by rw [π.map_dom, hat.map_dom]
        rw [← h1, ← h2, ← hw₁, ← hw₂]
        simp [Nat.add_assoc]
      refine ⟨NatCat.comp w₁ w₂ hw_cd, ?_⟩
      rw [hlhs, π.map_comp, hat.map_comp, π.map_comp]
      exact NatCat.comp_congr hw₁ hw₂ _ _
  refine ⟨?_, ?_⟩
  · -- Surjectivity of `Φ`
    intro c
    obtain ⟨w, rfl⟩ := hφ.1 c
    exact ⟨hat w, hΦ_hat_apply w⟩
  · -- Kernel completeness `Φ u = Φ v ↔ tensorConGen Ξ u v`
    intro u v
    refine ⟨fun hΦ_uv ↦ ?_, fun hcon ↦ tensorConGen_le Φ.ker_isStrictNatTensorCon hA9 hcon⟩
    obtain ⟨w₁, hw₁⟩ := hhat_surj u
    obtain ⟨w₂, hw₂⟩ := hhat_surj v
    have hdesc : ∀ x y, π x = π y → Φ x = Φ y := fun x y hxy ↦
      tensorConGen_le Φ.ker_isStrictNatTensorCon hA9 ((StrictNatTensorQuotient.eq_iff hr).mp hxy)
    have hφ_eq : φ w₁ = φ w₂ := by
      rw [← hΦ_hat_apply w₁, ← hΦ_hat_apply w₂, ← hdesc _ _ hw₁, ← hdesc _ _ hw₂, hΦ_uv]
    have hΩ_con : natCatConGen Ω w₁ w₂ := (hφ.2 w₁ w₂).mp hφ_eq
    have hhat_con : π (hat w₁) = π (hat w₂) := by
      let ψ := π.toNatCatHom.comp hat
      exact natCatConGen_le ψ.ker_isNatCatCon
        (fun p hp ↦ StrictNatTensorQuotient.sound hr (hA12 p hp)) hΩ_con
    exact (StrictNatTensorQuotient.eq_iff hr).mp (hw₁.trans (hhat_con.trans hw₂.symm))

/-- Combined East tensor category presentation theorem: assuming `(A2)`–`(A12)` (with `(A1)`
automatic by `NatCat.hom_nonempty_of_section_retraction`), `C` has tensor presentation
`TCat⟨Δ : Ξ⟩` via `Φ`. -/
theorem hasTensorCatPresentation_of_endomorphism
    {X : ℕ → Type u} {Δ : Type v} {C : Type w} [StrictNatTensorCat C]
    (lam rho : ℕ → C) (hld : ∀ n, NatCat.dom (lam n) = n) (hlc : ∀ n, NatCat.cod (lam n) = n + 1)
    (hrd : ∀ n, NatCat.dom (rho n) = n + 1) (hrc : ∀ n, NatCat.cod (rho n) = n)
    (hA2 : ∀ n, NatCat.comp (lam n) (rho n) ((hlc n).trans (hrd n).symm) = NatCat.idMor n)
    (R : ∀ n, Set (FreeMonoid (X n) × FreeMonoid (X n)))
    (φ_end : ∀ n, FreeMonoid (X n) →* NatCat.EndMonoid C n)
    (hA3 : ∀ n, HasMonoidPresentation (R n) (φ_end n))
    (Ω : Set (FreeNatCat (endoSrc (X := X)) endoTgt × FreeNatCat (endoSrc (X := X)) endoTgt))
    (hA4 : ∀ p ∈ Ω, endoLift lam rho hld hlc hrd hrc φ_end p.1 =
      endoLift lam rho hld hlc hrd hrc φ_end p.2)
    (w : ∀ n, FreeMonoid (X (n + 1)))
    (hA5_lr : ∀ n, (NatCat.comp (endoLam n) (endoRho n) rfl, NatCat.idMor n) ∈ Ω)
    (hA5_rl : ∀ n, (NatCat.comp (endoRho n) (endoLam n) rfl, embedWord (n + 1) (w n)) ∈ Ω)
    (hA6 : ∀ n, ∀ p ∈ R n, (embedWord n p.1, embedWord n p.2) ∈ Ω)
    (shift : ∀ n, X n → FreeMonoid (X (n + 1)))
    (hA7_lam : ∀ n (x : X n),
      (NatCat.comp (endoGen n x) (endoLam n) rfl,
        NatCat.comp (endoLam n) (embedWord (n + 1) (shift n x)) (by simp)) ∈ Ω)
    (hA7_rho : ∀ n (x : X n),
      (NatCat.comp (endoRho n) (endoGen n x) rfl,
        NatCat.comp (embedWord (n + 1) (shift n x)) (endoRho n) (by simp)) ∈ Ω)
    (hA8 : ∀ n (u : FreeMonoid (X (n + 1))), ∃ v : FreeMonoid (X n),
      natCatConGen Ω (embedWord (n + 1) (w n * u * w n))
        (embedWord (n + 1) (w n * FreeMonoid.lift (shift n) v * w n)))
    {dSrc dTgt : Δ → ℕ}
    {Ξ : Set (FreeStrictTensorCat dSrc dTgt × FreeStrictTensorCat dSrc dTgt)}
    {Φ : StrictNatTensorHom (FreeStrictTensorCat dSrc dTgt) C}
    (hA9 : ∀ p ∈ Ξ, Φ p.1 = Φ p.2)
    (hatEdge : EndoEdge X → FreeStrictTensorCat dSrc dTgt)
    (hA10 : ∀ x : EndoEdge X,
      Φ (hatEdge x) = endoLift lam rho hld hlc hrd hrc φ_end (FreeNatCat.of x))
    (hA11 : ∀ (x : Δ) (m n : ℕ), ∃ u : FreeNatCat (endoSrc (X := X)) endoTgt,
      tensorConGen Ξ (whiskerTensorEdge x m n)
        (FreeNatCat.lift hatEdge
          (fun y ↦ by rw [← Φ.map_dom, hA10, NatCatHom.map_dom, FreeNatCat.dom_of])
          (fun y ↦ by rw [← Φ.map_cod, hA10, NatCatHom.map_cod, FreeNatCat.cod_of]) u))
    (hA12 : ∀ p ∈ Ω, tensorConGen Ξ
      (FreeNatCat.lift hatEdge
        (fun y ↦ by rw [← Φ.map_dom, hA10, NatCatHom.map_dom, FreeNatCat.dom_of])
        (fun y ↦ by rw [← Φ.map_cod, hA10, NatCatHom.map_cod, FreeNatCat.cod_of]) p.1)
      (FreeNatCat.lift hatEdge
        (fun y ↦ by rw [← Φ.map_dom, hA10, NatCatHom.map_dom, FreeNatCat.dom_of])
        (fun y ↦ by rw [← Φ.map_cod, hA10, NatCatHom.map_cod, FreeNatCat.cod_of]) p.2)) :
    HasTensorCatPresentation dSrc dTgt Ξ Φ :=
  hasTensorCatPresentation_of_natCatPresentation
    (hasNatCatPresentation_of_endomorphism lam rho hld hlc hrd hrc hA2 R φ_end hA3 Ω hA4 w
      hA5_lr hA5_rl hA6 shift hA7_lam hA7_rho hA8)
    hA9 hatEdge hA10 hA11 hA12

end TensorConversionTheorem
end PaperLib.CategoryTheory
