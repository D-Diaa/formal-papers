module

public import PaperLib.Algebra.Universal.FactorCongruence
public import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Congruence Subalgebras, Diagonal Congruences, Factorability, and Freese–McKenzie Representation

This module builds the core infrastructure for Freese–McKenzie modular commutator theory and
product congruence factorability over `FirstOrder.Language`:

- **Congruence subalgebras and diagonal congruences**: `Congruence.substructure` ($A(\alpha)
  \subseteq A \times A$), diagonal embedding `Congruence.diagEmbedding`, projections
  `Congruence.fstHom` and `Congruence.sndHom`, swap automorphism `Congruence.swapEquiv`, top
  identification `Congruence.topSubstructureEquivProd`, and diagonal congruence
  `Congruence.diagonalCongruence` ($\Delta_{\alpha, \beta}$) with swap invariance and join-kernel
  identities.
- **Product congruence factorability**: `HasFactorableProdCongruences`,
  `HasFactorablePiCongruences`, and the explicit order isomorphism `Congruence.piOrderIso` when
  all factors are nonempty.
- **Freese–McKenzie diagonal representation, symmetry, complete join-distributivity, and surjective
  homomorphism persistence**: under Day shifting terms `IsDayTermSeqOn L M m`, diagonal
  characterization of centralization and commutators
  (`IsDayTermSeqOn.centralizesMod_iff_diagonalCongruence`,
  `IsDayTermSeqOn.commutator_rel_iff_diagonalCongruence`,
  `IsDayTermSeqOn.commutator_eq_map_snd_diagonalCongruence_inf_ker_fst`), symmetry
  (`CentralizesMod.symm`, `IsDayTermSeqOn.commutator_comm`), complete join-distributivity
  (`IsDayTermSeqOn.centralizesMod_iSup_right_iff`, `IsDayTermSeqOn.commutator_iSup_right`,
  `IsDayTermSeqOn.commutator_iSup_left`, `IsDayTermSeqOn.commutator_sup_right`,
  `IsDayTermSeqOn.commutator_sup_left`), surjective homomorphism persistence
  (`IsDayTermSeqOn.commutator_sup_ker_eq_comap_of_surjective`,
  `IsDayTermSeqOn.map_commutator_sup_ker_of_surjective`,
  `IsDayTermSeqOn.comap_commutator_of_surjective`), and quotient correspondence formulas
  (`IsDayTermSeqOn.correspondence_commutator_sup`,
  `IsDayTermSeqOn.correspondence_commutator_of_le`).

## Main declarations

- `FirstOrder.Language.Congruence.substructure`, `FirstOrder.Language.Congruence.diagEmbedding`,
  `FirstOrder.Language.Congruence.fstHom`, `FirstOrder.Language.Congruence.sndHom`,
  `FirstOrder.Language.Congruence.swapEquiv`,
  `FirstOrder.Language.Congruence.topSubstructureEquivProd`,
  `FirstOrder.Language.Congruence.diagonalCongruence`.
- `FirstOrder.Language.HasFactorableProdCongruences`,
  `FirstOrder.Language.HasFactorablePiCongruences`, `FirstOrder.Language.Congruence.piOrderIso`.
- `FirstOrder.Language.CentralizesMod.comap`, `FirstOrder.Language.Congruence.map_commutator_le`,
  `FirstOrder.Language.IsDayTermSeqOn.substructure`,
  `FirstOrder.Language.IsDayTermSeqOn.centralizesMod_iff_diagonalCongruence`,
  `FirstOrder.Language.IsDayTermSeqOn.centralizesMod_iff_commutator_le`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_rel_iff_diagonalCongruence`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_eq_map_snd_diagonalCongruence_inf_ker_fst`,
  `FirstOrder.Language.CentralizesMod.symm`, `FirstOrder.Language.IsDayTermSeqOn.commutator_comm`,
  `FirstOrder.Language.IsDayTermSeqOn.centralizesMod_iSup_right_iff`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_iSup_right`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_iSup_left`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_sup_right`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_sup_left`,
  `FirstOrder.Language.IsDayTermSeqOn.commutator_sup_ker_eq_comap_of_surjective`,
  `FirstOrder.Language.IsDayTermSeqOn.map_commutator_sup_ker_of_surjective`,
  `FirstOrder.Language.IsDayTermSeqOn.comap_commutator_of_surjective`,
  `FirstOrder.Language.IsDayTermSeqOn.correspondence_commutator_sup`,
  `FirstOrder.Language.IsDayTermSeqOn.correspondence_commutator_of_le`.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

/-! ### Congruence Subalgebras and Diagonal Congruences -/

namespace Congruence

section SubstructureAndDiagonal

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The congruence subalgebra `A(α) = {(x, y) ∈ M × M | α x y}` as an `L`-substructure of
`M × M`. -/
def substructure (α : L.Congruence M) : L.Substructure (M × M) where
  carrier := {p : M × M | α p.1 p.2}
  fun_mem {_} f _ hx := α.fun_equiv f hx

/-- Definitional unfolding of `α.substructure`. -/
theorem substructure_def (α : L.Congruence M) :
    α.substructure = ⟨{p : M × M | α p.1 p.2}, fun {_} f _ hx ↦ α.fun_equiv f hx⟩ := rfl

/-- Membership characterization of the congruence subalgebra `α.substructure`. -/
@[simp, grind =] theorem mem_substructure_iff (α : L.Congruence M) {p : M × M} :
    p ∈ α.substructure ↔ α p.1 p.2 := Iff.rfl

/-- Diagonal `L`-embedding `δ_α : M ↪[L] α.substructure` sending `a ↦ ⟨(a, a), α.refl a⟩`. -/
def diagEmbedding (α : L.Congruence M) : M ↪[L] α.substructure where
  toFun a := ⟨(a, a), α.refl a⟩
  inj' _ _ h := (Prod.mk.inj (congrArg Subtype.val h)).1
  map_fun' _ _ := Subtype.ext rfl
  map_rel' _ _ := and_self_iff

/-- Definitional unfolding of `α.diagEmbedding`. -/
theorem diagEmbedding_def (α : L.Congruence M) :
    α.diagEmbedding =
      ⟨⟨fun a ↦ ⟨(a, a), α.refl a⟩, fun _ _ h ↦ (Prod.mk.inj (congrArg Subtype.val h)).1⟩,
       fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ and_self_iff⟩ := rfl

/-- Pointwise evaluation of `α.diagEmbedding` at `a : M`. -/
@[simp, grind =] theorem diagEmbedding_apply (α : L.Congruence M) (a : M) :
    α.diagEmbedding a = ⟨(a, a), α.refl a⟩ := rfl

/-- First coordinate projection `π₁ : α.substructure →[L] M`. -/
def fstHom (α : L.Congruence M) : α.substructure →[L] M :=
  (Hom.fst L M M).comp α.substructure.subtype.toHom

/-- Definitional unfolding of `α.fstHom`. -/
theorem fstHom_def (α : L.Congruence M) :
    α.fstHom = (Hom.fst L M M).comp α.substructure.subtype.toHom := rfl

/-- Pointwise evaluation of `α.fstHom`. -/
@[simp, grind =] theorem fstHom_apply (α : L.Congruence M) (p : α.substructure) :
    α.fstHom p = p.1.1 := rfl

/-- Second coordinate projection `π₂ : α.substructure →[L] M`. -/
def sndHom (α : L.Congruence M) : α.substructure →[L] M :=
  (Hom.snd L M M).comp α.substructure.subtype.toHom

/-- Definitional unfolding of `α.sndHom`. -/
theorem sndHom_def (α : L.Congruence M) :
    α.sndHom = (Hom.snd L M M).comp α.substructure.subtype.toHom := rfl

/-- Pointwise evaluation of `α.sndHom`. -/
@[simp, grind =] theorem sndHom_apply (α : L.Congruence M) (p : α.substructure) :
    α.sndHom p = p.1.2 := rfl

/-- Composing `α.fstHom` with `α.diagEmbedding` yields the identity on `M`. -/
@[simp] theorem fstHom_comp_diagEmbedding (α : L.Congruence M) :
    α.fstHom.comp α.diagEmbedding.toHom = Hom.id L M := rfl

/-- Composing `α.sndHom` with `α.diagEmbedding` yields the identity on `M`. -/
@[simp] theorem sndHom_comp_diagEmbedding (α : L.Congruence M) :
    α.sndHom.comp α.diagEmbedding.toHom = Hom.id L M := rfl

/-- The first projection `α.fstHom : α.substructure →[L] M` is surjective. -/
theorem fstHom_surjective (α : L.Congruence M) : Function.Surjective α.fstHom :=
  fun x ↦ ⟨α.diagEmbedding x, rfl⟩

/-- The second projection `α.sndHom : α.substructure →[L] M` is surjective. -/
theorem sndHom_surjective (α : L.Congruence M) : Function.Surjective α.sndHom :=
  fun x ↦ ⟨α.diagEmbedding x, rfl⟩

/-- Swap `L`-automorphism `σ_α : α.substructure ≃[L] α.substructure` sending `(x, y) ↦ (y, x)`. -/
def swapEquiv (α : L.Congruence M) : α.substructure ≃[L] α.substructure where
  toFun p := ⟨(p.1.2, p.1.1), α.symm p.2⟩
  invFun p := ⟨(p.1.2, p.1.1), α.symm p.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_fun' _ _ := Subtype.ext rfl
  map_rel' _ _ := and_comm

/-- Definitional unfolding of `α.swapEquiv`. -/
theorem swapEquiv_def (α : L.Congruence M) :
    α.swapEquiv =
      ⟨⟨fun p ↦ ⟨(p.1.2, p.1.1), α.symm p.2⟩, fun p ↦ ⟨(p.1.2, p.1.1), α.symm p.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩,
       fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ and_comm⟩ := rfl

/-- Pointwise evaluation of `α.swapEquiv`. -/
@[simp, grind =] theorem swapEquiv_apply (α : L.Congruence M) (p : α.substructure) :
    α.swapEquiv p = ⟨(p.1.2, p.1.1), α.symm p.2⟩ := rfl

/-- `α.swapEquiv` is its own inverse. -/
@[simp] theorem swapEquiv_symm (α : L.Congruence M) : α.swapEquiv.symm = α.swapEquiv := rfl

/-- `α.swapEquiv` fixes the diagonal embedding pointwise. -/
@[simp] theorem swapEquiv_comp_diagEmbedding (α : L.Congruence M) :
    α.swapEquiv.toHom.comp α.diagEmbedding.toHom = α.diagEmbedding.toHom := rfl

/-- Precomposing `α.fstHom` with `α.swapEquiv` yields `α.sndHom`. -/
@[simp] theorem fstHom_comp_swapEquiv (α : L.Congruence M) :
    α.fstHom.comp α.swapEquiv.toHom = α.sndHom := rfl

/-- Precomposing `α.sndHom` with `α.swapEquiv` yields `α.fstHom`. -/
@[simp] theorem sndHom_comp_swapEquiv (α : L.Congruence M) :
    α.sndHom.comp α.swapEquiv.toHom = α.fstHom := rfl

/-- The meet of the two projection kernels on `α.substructure` is `⊥`. -/
@[simp] theorem ker_fstHom_inf_ker_sndHom (α : L.Congruence M) :
    ker α.fstHom ⊓ ker α.sndHom = ⊥ :=
  ext fun _ _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ Subtype.ext (Prod.ext h₁ h₂), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

variable (L M) in
/-- Canonical `L`-isomorphism `(⊤ : L.Congruence M).substructure ≃[L] M × M`. -/
def topSubstructureEquivProd :
    (⊤ : L.Congruence M).substructure ≃[L] M × M where
  toFun p := p.1
  invFun p := ⟨p, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

variable (L M) in
/-- Definitional unfolding of `topSubstructureEquivProd L M`. -/
theorem topSubstructureEquivProd_def :
    topSubstructureEquivProd L M =
      ⟨⟨Subtype.val, fun p ↦ ⟨p, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
       fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩ := rfl

/-- Forward evaluation of `topSubstructureEquivProd L M`. -/
@[simp, grind =] theorem topSubstructureEquivProd_apply (p : (⊤ : L.Congruence M).substructure) :
    topSubstructureEquivProd L M p = p.1 := rfl

/-- Inverse evaluation of `topSubstructureEquivProd L M`. -/
@[simp, grind =] theorem topSubstructureEquivProd_symm_apply (p : M × M) :
    (topSubstructureEquivProd L M).symm p = ⟨p, trivial⟩ := rfl

/-- Diagonal congruence `Δ_{α, β} = Cg_{A(α)}({((u, u), (v, v)) | β u v})` on `α.substructure`,
realized as the pushforward `β.map α.diagEmbedding.toHom`. -/
def diagonalCongruence (α β : L.Congruence M) : L.Congruence α.substructure :=
  β.map α.diagEmbedding.toHom

/-- Definitional unfolding of `α.diagonalCongruence β`. -/
theorem diagonalCongruence_def (α β : L.Congruence M) :
    α.diagonalCongruence β = β.map α.diagEmbedding.toHom := rfl

/-- Universal inclusion characterization of `α.diagonalCongruence β ≤ θ`. -/
@[simp, grind =] theorem diagonalCongruence_le_iff {α β : L.Congruence M}
    {θ : L.Congruence α.substructure} :
    α.diagonalCongruence β ≤ θ ↔
      ∀ ⦃u v : M⦄, β u v → θ (α.diagEmbedding u) (α.diagEmbedding v) := by
  rw [diagonalCongruence_def, map_le_iff]; rfl

/-- Every pair `(u, v)` related by `β` induces a `Δ_{α, β}`-related diagonal pair. -/
theorem diagonalCongruence_diagEmbedding {α β : L.Congruence M} {u v : M} (h : β u v) :
    α.diagonalCongruence β (α.diagEmbedding u) (α.diagEmbedding v) :=
  rel_map_of_rel (φ := α.diagEmbedding.toHom) h

/-- Monotonicity of `α.diagonalCongruence β` in `β`. -/
theorem diagonalCongruence_mono (α : L.Congruence M) {β₁ β₂ : L.Congruence M} (h : β₁ ≤ β₂) :
    α.diagonalCongruence β₁ ≤ α.diagonalCongruence β₂ :=
  map_mono α.diagEmbedding.toHom h

/-- `α.diagonalCongruence β` is invariant under pushforward along `α.swapEquiv`. -/
@[simp] theorem map_diagonalCongruence_swapEquiv (α β : L.Congruence M) :
    (α.diagonalCongruence β).map α.swapEquiv.toHom = α.diagonalCongruence β := by
  rw [diagonalCongruence_def, ← map_comp, swapEquiv_comp_diagEmbedding]

/-- `α.diagonalCongruence β` is invariant under pullback along `α.swapEquiv`. -/
@[simp] theorem comap_diagonalCongruence_swapEquiv (α β : L.Congruence M) :
    (α.diagonalCongruence β).comap α.swapEquiv.toHom = α.diagonalCongruence β := by
  conv_lhs => rw [← map_diagonalCongruence_swapEquiv α β]
  rw [comap_map_of_surjective α.swapEquiv.surjective,
    (ker_eq_bot_iff α.swapEquiv.toHom).mpr α.swapEquiv.injective, sup_bot_eq]

/-- Swap invariance of `α.diagonalCongruence β` on pairs in `α.substructure`. -/
@[grind =] theorem diagonalCongruence_swap_iff (α β : L.Congruence M)
    {p q : α.substructure} :
    α.diagonalCongruence β (α.swapEquiv p) (α.swapEquiv q) ↔ α.diagonalCongruence β p q := by
  change (α.diagonalCongruence β).comap α.swapEquiv.toHom p q ↔ α.diagonalCongruence β p q
  rw [comap_diagonalCongruence_swapEquiv]

/-- Pushing `α.diagonalCongruence β` forward along `α.fstHom` recovers `β`. -/
@[simp] theorem map_diagonalCongruence_fstHom (α β : L.Congruence M) :
    (α.diagonalCongruence β).map α.fstHom = β := by
  rw [diagonalCongruence_def, ← map_comp, fstHom_comp_diagEmbedding, map_id]

/-- Pushing `α.diagonalCongruence β` forward along `α.sndHom` recovers `β`. -/
@[simp] theorem map_diagonalCongruence_sndHom (α β : L.Congruence M) :
    (α.diagonalCongruence β).map α.sndHom = β := by
  rw [diagonalCongruence_def, ← map_comp, sndHom_comp_diagEmbedding, map_id]

/-- `α.diagonalCongruence β` lies below `β.comap α.fstHom`. -/
theorem diagonalCongruence_le_comap_fstHom (α β : L.Congruence M) :
    α.diagonalCongruence β ≤ β.comap α.fstHom :=
  diagonalCongruence_le_iff.mpr fun _ _ h ↦ h

/-- `α.diagonalCongruence β` lies below `β.comap α.sndHom`. -/
theorem diagonalCongruence_le_comap_sndHom (α β : L.Congruence M) :
    α.diagonalCongruence β ≤ β.comap α.sndHom :=
  diagonalCongruence_le_iff.mpr fun _ _ h ↦ h

/-- Join identity `Δ_{α, β} ⊔ ker π₁ = π₁*(β)` on `α.substructure`. -/
theorem diagonalCongruence_sup_ker_fstHom (α β : L.Congruence M) :
    α.diagonalCongruence β ⊔ ker α.fstHom = β.comap α.fstHom := by
  refine le_antisymm (sup_le (diagonalCongruence_le_comap_fstHom α β) (ker_le_comap α.fstHom β))
    fun p q hpq ↦ ?_
  let θ := α.diagonalCongruence β ⊔ ker α.fstHom
  have hβ : β p.1.1 q.1.1 := (comap_rel α.fstHom β).mp hpq
  have h1 : ker α.fstHom p (α.diagEmbedding p.1.1) := rfl
  have h2 : ker α.fstHom (α.diagEmbedding q.1.1) q := rfl
  exact θ.trans (le_sup_right (b := ker α.fstHom) h1)
    (θ.trans (le_sup_left (a := α.diagonalCongruence β) (diagonalCongruence_diagEmbedding hβ))
      (le_sup_right (b := ker α.fstHom) h2))

/-- Join identity `Δ_{α, β} ⊔ ker π₂ = π₂*(β)` on `α.substructure`. -/
theorem diagonalCongruence_sup_ker_sndHom (α β : L.Congruence M) :
    α.diagonalCongruence β ⊔ ker α.sndHom = β.comap α.sndHom := by
  refine le_antisymm (sup_le (diagonalCongruence_le_comap_sndHom α β) (ker_le_comap α.sndHom β))
    fun p q hpq ↦ ?_
  let θ := α.diagonalCongruence β ⊔ ker α.sndHom
  have hβ : β p.1.2 q.1.2 := (comap_rel α.sndHom β).mp hpq
  have h1 : ker α.sndHom p (α.diagEmbedding p.1.2) := rfl
  have h2 : ker α.sndHom (α.diagEmbedding q.1.2) q := rfl
  exact θ.trans (le_sup_right (b := ker α.sndHom) h1)
    (θ.trans (le_sup_left (a := α.diagonalCongruence β) (diagonalCongruence_diagEmbedding hβ))
      (le_sup_right (b := ker α.sndHom) h2))

/-- Pushing `ker α.fstHom` forward along `α.sndHom` recovers `α`. -/
@[simp] theorem map_ker_fstHom_sndHom (α : L.Congruence M) :
    (ker α.fstHom).map α.sndHom = α := by
  refine le_antisymm (map_le_iff.mpr fun p q hpq ↦ ?_) fun x y hxy ↦ ?_
  · rw [ker_rel, fstHom_apply, fstHom_apply] at hpq
    exact α.trans (α.symm (hpq ▸ p.2)) q.2
  · exact rel_map_of_rel (φ := α.sndHom) (c := ker α.fstHom)
      (x := α.diagEmbedding x) (y := ⟨(x, y), hxy⟩) rfl

/-- Pushing `ker α.sndHom` forward along `α.fstHom` recovers `α`. -/
@[simp] theorem map_ker_sndHom_fstHom (α : L.Congruence M) :
    (ker α.sndHom).map α.fstHom = α := by
  refine le_antisymm (map_le_iff.mpr fun p q hpq ↦ ?_) fun x y hxy ↦ ?_
  · rw [ker_rel, sndHom_apply, sndHom_apply] at hpq
    exact α.trans p.2 (α.symm (hpq ▸ q.2))
  · exact rel_map_of_rel (φ := α.fstHom) (c := ker α.sndHom)
      (x := ⟨(x, y), hxy⟩) (y := α.diagEmbedding y) rfl

end SubstructureAndDiagonal

end Congruence

/-! ### Product Congruence Factorability -/

section ProductFactorability

/-- A binary direct product `M × N` has *factorable congruences* if every congruence on `M × N` is
of the form `θ₁.prod θ₂` for congruences `θ₁` on `M` and `θ₂` on `N`. -/
def HasFactorableProdCongruences (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ θ : L.Congruence (M × N), ∃ (θ₁ : L.Congruence M) (θ₂ : L.Congruence N), θ = θ₁.prod θ₂

/-- Definitional unfolding of `HasFactorableProdCongruences L M N`. -/
theorem hasFactorableProdCongruences_def (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : HasFactorableProdCongruences L M N =
      ∀ θ : L.Congruence (M × N),
        ∃ (θ₁ : L.Congruence M) (θ₂ : L.Congruence N), θ = θ₁.prod θ₂ := rfl

/-- Characterization of `HasFactorableProdCongruences L M N`. -/
@[grind =] theorem hasFactorableProdCongruences_iff {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] : HasFactorableProdCongruences L M N ↔
      ∀ θ : L.Congruence (M × N),
        ∃ (θ₁ : L.Congruence M) (θ₂ : L.Congruence N), θ = θ₁.prod θ₂ := Iff.rfl

/-- An indexed direct product `∀ i, A i` has *factorable congruences* if every congruence on
`∀ i, A i` equals `Congruence.pi ψ` for some family `ψ : ∀ i, L.Congruence (A i)`. -/
def HasFactorablePiCongruences (L : Language.{u, v}) {ι : Type*} (A : ι → Type*)
    [∀ i, L.Structure (A i)] : Prop :=
  ∀ θ : L.Congruence (∀ i, A i), ∃ ψ : ∀ i, L.Congruence (A i), θ = Congruence.pi ψ

/-- Definitional unfolding of `HasFactorablePiCongruences L A`. -/
theorem hasFactorablePiCongruences_def (L : Language.{u, v}) {ι : Type*} (A : ι → Type*)
    [∀ i, L.Structure (A i)] : HasFactorablePiCongruences L A =
      ∀ θ : L.Congruence (∀ i, A i), ∃ ψ : ∀ i, L.Congruence (A i), θ = Congruence.pi ψ := rfl

/-- Characterization of `HasFactorablePiCongruences L A`. -/
@[grind =] theorem hasFactorablePiCongruences_iff {L : Language.{u, v}} {ι : Type*}
    {A : ι → Type*} [∀ i, L.Structure (A i)] : HasFactorablePiCongruences L A ↔
      ∀ θ : L.Congruence (∀ i, A i), ∃ ψ : ∀ i, L.Congruence (A i), θ = Congruence.pi ψ := Iff.rfl

namespace Congruence

section PiOrderIso

variable {L : Language.{u, v}} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]

/-- When all factors `A i` are nonempty, coordinate projection `Hom.proj L A i` is surjective. -/
theorem proj_surjective [hne : ∀ i, Nonempty (A i)] (i : ι) :
    Function.Surjective (Hom.proj L A i) := by
  intro a; classical
  let c : ∀ j, A j := fun j ↦ Classical.choice (hne j)
  exact ⟨Function.update c i a, by simp⟩

/-- Pushing `Congruence.pi ψ` forward along `Hom.proj L A i` recovers `ψ i` when all factors are
nonempty. -/
@[simp] theorem map_pi_proj [hne : ∀ i, Nonempty (A i)] (ψ : ∀ j, L.Congruence (A j)) (i : ι) :
    (pi ψ).map (Hom.proj L A i) = ψ i := by
  refine le_antisymm (map_le_iff.mpr (iInf_le _ i)) fun a b hab ↦ ?_
  classical
  let c : ∀ j, A j := fun j ↦ Classical.choice (hne j)
  have hrel : pi ψ (Function.update c i a) (Function.update c i b) := by
    rw [pi_rel]; intro j; by_cases hj : j = i
    · subst hj; simpa using hab
    · simp [hj, (ψ j).refl]
  simpa using rel_map_of_rel (φ := Hom.proj L A i) hrel

/-- When all factors `A i` are nonempty, `Congruence.pi` reflects and preserves order. -/
theorem pi_le_pi_iff [∀ i, Nonempty (A i)] {ψ₁ ψ₂ : ∀ i, L.Congruence (A i)} :
    pi ψ₁ ≤ pi ψ₂ ↔ ψ₁ ≤ ψ₂ :=
  ⟨fun h i ↦ by
    rw [← map_pi_proj ψ₁ i, ← map_pi_proj ψ₂ i]; exact map_mono (Hom.proj L A i) h,
   fun h x y hxy ↦ (pi_rel ψ₂).mpr fun i ↦ h i ((pi_rel ψ₁).mp hxy i)⟩

/-- When all factors `A i` are nonempty, `Congruence.pi` is injective. -/
theorem pi_injective [∀ i, Nonempty (A i)] :
    Function.Injective (pi (L := L) (A := A)) :=
  fun _ _ h ↦ le_antisymm (pi_le_pi_iff.mp h.le) (pi_le_pi_iff.mp h.ge)

/-- Canonical order isomorphism `(∀ i, L.Congruence (A i)) ≃o L.Congruence (∀ i, A i)` induced by
product congruence factorability when every factor `A i` is nonempty. -/
def piOrderIso [∀ i, Nonempty (A i)] (h : HasFactorablePiCongruences L A) :
    (∀ i, L.Congruence (A i)) ≃o L.Congruence (∀ i, A i) where
  toFun := pi
  invFun θ i := θ.map (Hom.proj L A i)
  left_inv ψ := funext fun i ↦ map_pi_proj ψ i
  right_inv θ := by
    obtain ⟨ψ, rfl⟩ := h θ
    exact congrArg pi (funext fun i ↦ map_pi_proj ψ i)
  map_rel_iff' := pi_le_pi_iff

/-- Definitional unfolding of `Congruence.piOrderIso h`. -/
theorem piOrderIso_def [∀ i, Nonempty (A i)] (h : HasFactorablePiCongruences L A) :
    piOrderIso h =
      ⟨⟨pi, fun θ i ↦ θ.map (Hom.proj L A i), fun ψ ↦ funext fun i ↦ map_pi_proj ψ i,
        fun θ ↦ by obtain ⟨ψ, rfl⟩ := h θ; exact congrArg pi (funext fun i ↦ map_pi_proj ψ i)⟩,
       pi_le_pi_iff⟩ := rfl

/-- Forward evaluation of `Congruence.piOrderIso h` as `Congruence.pi`. -/
@[simp, grind =] theorem piOrderIso_apply [∀ i, Nonempty (A i)]
    (h : HasFactorablePiCongruences L A) (ψ : ∀ i, L.Congruence (A i)) :
    piOrderIso h ψ = pi ψ := rfl

/-- Inverse evaluation of `Congruence.piOrderIso h` at coordinate `i` as pushforward along
`Hom.proj L A i`. -/
@[simp, grind =] theorem piOrderIso_symm_apply [∀ i, Nonempty (A i)]
    (h : HasFactorablePiCongruences L A) (θ : L.Congruence (∀ i, A i)) (i : ι) :
    (piOrderIso h).symm θ i = θ.map (Hom.proj L A i) := rfl

end PiOrderIso

end Congruence

end ProductFactorability

/-! ### Freese–McKenzie Diagonal Representation, Symmetry, Join-Distributivity, and Persistence -/

section ModularCommutatorCore

section GeneralHom

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private lemma isPolyOp_map_hom (φ : M →[L] N) {ι : Type*} {t : M → (ι → M) → M}
    (ht : IsPolyOp L t) :
    ∃ t' : N → (ι → N) → N, IsPolyOp L t' ∧
      ∀ (a : M) (u : ι → M), φ (t a u) = t' (φ a) (fun i ↦ φ (u i)) := by
  induction ht with
  | fst => exact ⟨fun a _ ↦ a, .fst, fun _ _ ↦ rfl⟩
  | proj i => exact ⟨fun _ u ↦ u i, .proj i, fun _ _ ↦ rfl⟩
  | const c => exact ⟨fun _ _ ↦ φ c, .const (φ c), fun _ _ ↦ rfl⟩
  | funMap f _ ih =>
    choose g' hg' hval using ih
    refine ⟨fun a u ↦ Structure.funMap f (fun j ↦ g' j a u), .funMap f hg', fun a u ↦ ?_⟩
    rw [φ.map_fun]; exact congrArg (Structure.funMap f) (funext fun j ↦ hval j a u)

/-- Pulling back `CentralizesMod` along any `L`-homomorphism `φ : M →[L] N`. -/
theorem CentralizesMod.comap (φ : M →[L] N) {α β : L.Congruence M} {ψ : L.Congruence N}
    (h : CentralizesMod L (α.map φ) (β.map φ) ψ) :
    CentralizesMod L α β (ψ.comap φ) := by
  intro k t ht a b hab u v huv hta
  obtain ⟨t', ht', hval⟩ := isPolyOp_map_hom φ ht
  rw [Congruence.comap_rel, hval a u, hval a v] at hta
  rw [Congruence.comap_rel, hval b u, hval b v]
  exact h k t' ht' (Congruence.rel_map_of_rel hab) (fun i ↦ Congruence.rel_map_of_rel (huv i)) hta

/-- Covariant monotonicity of `Congruence.commutator` under pushforward along any `φ : M →[L] N`. -/
theorem Congruence.map_commutator_le (φ : M →[L] N) (α β : L.Congruence M) :
    (α.commutator β).map φ ≤ (α.map φ).commutator (β.map φ) :=
  map_le_iff.mpr <| commutator_le_of_centralizesMod <|
    (centralizesMod_commutator (α.map φ) (β.map φ)).comap φ

end GeneralHom

section DiagonalTransfer

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma rel_of_diagonalCongruence_of_centralizesMod {α β δ : L.Congruence M}
    (hC : CentralizesMod L β α δ) {p q : α.substructure}
    (hΔ : α.diagonalCongruence β p q) (hp : δ p.1.1 p.1.2) : δ q.1.1 q.1.2 := by
  rw [Congruence.diagonalCongruence_def, Congruence.map_def,
    Congruence.conGen_iff_reflTransGen_malcevStep] at hΔ
  induction hΔ with
  | refl => exact hp
  | @tail a b _ hstep ih =>
    rcases hstep with ⟨f, x, y, hf, hgen, rfl, rfl⟩
    obtain ⟨u, v, huv, rfl, rfl⟩ :
        ∃ u v : M, β u v ∧ x = α.diagEmbedding u ∧ y = α.diagEmbedding v := by
      rcases hgen with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
      · exact ⟨u, v, huv, rfl, rfl⟩
      · exact ⟨v, u, β.symm huv, rfl, rfl⟩
    obtain ⟨r, t, params, htp⟩ := isUnaryPolyOp_iff_exists_term.mp hf
    let g : Unit ⊕ Fin r → M → (Fin r → M) → M := Sum.elim (fun _ z _ ↦ z) (fun j _ w ↦ w j)
    let T : M → (Fin r → M) → M := fun z w ↦ t.realize (Sum.elim (fun _ ↦ z) w)
    have hT : IsPolyOp L T := by
      have hTeq : T = fun z w ↦ t.realize (fun k ↦ g k z w) :=
        funext fun z ↦ funext fun w ↦ congrArg t.realize (funext fun s ↦ by cases s <;> rfl)
      rw [hTeq]
      exact IsPolyOp.realize_term t (g := g) (Sum.rec (fun _ ↦ .fst) fun j ↦ .proj j)
    have hcoord (z : M) :
        (f (α.diagEmbedding z)).1.1 = T z (fun j ↦ (params j).1.1) ∧
        (f (α.diagEmbedding z)).1.2 = T z (fun j ↦ (params j).1.2) := by
      have hfst : α.fstHom (f (α.diagEmbedding z)) = T z (fun j ↦ (params j).1.1) := by
        rw [htp, ← HomClass.realize_term α.fstHom]
        exact congrArg t.realize (funext fun s ↦ by cases s <;> rfl)
      have hsnd : α.sndHom (f (α.diagEmbedding z)) = T z (fun j ↦ (params j).1.2) := by
        rw [htp, ← HomClass.realize_term α.sndHom]
        exact congrArg t.realize (funext fun s ↦ by cases s <;> rfl)
      exact ⟨hfst, hsnd⟩
    rw [(hcoord u).1, (hcoord u).2] at ih
    rw [(hcoord v).1, (hcoord v).2]
    exact hC r T hT huv (fun j ↦ (params j).2) ih

private lemma diagonalCongruence_polyOp {α β : L.Congruence M} {ι : Type*}
    {t : M → (ι → M) → M} (ht : IsPolyOp L t) {a b : M} (hab : α a b) {u v : ι → M}
    (huv : ∀ i, β (u i) (v i)) :
    α.diagonalCongruence β
      ⟨(t a u, t b u), ht.congr_congruence α hab (fun _ ↦ α.refl _)⟩
      ⟨(t a v, t b v), ht.congr_congruence α hab (fun _ ↦ α.refl _)⟩ := by
  induction ht with
  | fst => exact (α.diagonalCongruence β).refl ⟨(a, b), hab⟩
  | proj i => exact Congruence.diagonalCongruence_diagEmbedding (huv i)
  | const c => exact (α.diagonalCongruence β).refl (α.diagEmbedding c)
  | funMap f _ ih => exact (α.diagonalCongruence β).fun_equiv f ih

end DiagonalTransfer

namespace IsDayTermSeqOn

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
  {m : Fin (n + 1) → L.Term (Fin 4)}

/-- Every congruence subalgebra `α.substructure` inherits Day shifting terms coordinatewise. -/
theorem substructure (hm : IsDayTermSeqOn L M m) (α : L.Congruence M) :
    IsDayTermSeqOn L α.substructure m :=
  (hm.prod hm).restrictSubstructure

private lemma shift_ker_fstHom (hm : IsDayTermSeqOn L M m) {α β : L.Congruence M}
    {p q : α.substructure} (hΔ : α.diagonalCongruence β p q) (hfst : p.1.1 = q.1.1) {w : M}
    (hw₁ : α w p.1.2) (hw₂ : α w q.1.2) :
    α.diagonalCongruence β ⟨(w, p.1.2), hw₁⟩ ⟨(w, q.1.2), hw₂⟩ :=
  (hm.substructure α).shiftRel
    (ρ := Congruence.ker α.sndHom) (β := Congruence.ker α.fstHom) (γ := α.diagonalCongruence β)
    (Congruence.ker α.sndHom).refl (fun _ _ h ↦ (Congruence.ker α.sndHom).symm h)
    (fun t _ _ h ↦ (Congruence.ker α.sndHom).realize_term_equiv t h)
    (fun u v h₂ h₁ ↦ by
      have heq : u = v := Subtype.ext (Prod.ext h₁ h₂)
      exact heq ▸ (α.diagonalCongruence β).refl u)
    (rfl : (⟨(w, p.1.2), hw₁⟩ : α.substructure).1.2 = p.1.2)
    (rfl : q.1.2 = (⟨(w, q.1.2), hw₂⟩ : α.substructure).1.2)
    hfst hΔ rfl

private lemma centralizesMod_of_diagonalCongruence_le (hm : IsDayTermSeqOn L M m)
    {α β δ : L.Congruence M}
    (hηδ : ∀ ⦃x y : M⦄ (hxy : α x y),
      α.diagonalCongruence β (α.diagEmbedding x) ⟨(x, y), hxy⟩ → δ x y) :
    CentralizesMod L α β δ := by
  have hshift_inf : ∀ ⦃u v : α.substructure⦄,
      Congruence.ker α.fstHom u v → α.diagonalCongruence β u v → δ.comap α.sndHom u v := by
    intro u v hfst hΔ
    have hfst' : u.1.1 = v.1.1 := hfst
    have hα : α u.1.2 v.1.2 := α.trans (α.symm (hfst' ▸ u.2)) v.2
    exact hηδ hα (hm.shift_ker_fstHom hΔ hfst' (α.refl u.1.2) hα)
  intro k t ht a b hab u v huv hta
  let p : α.substructure := ⟨(t a u, t b u), ht.congr_congruence α hab (fun _ ↦ α.refl _)⟩
  let q : α.substructure := ⟨(t a v, t b v), ht.congr_congruence α hab (fun _ ↦ α.refl _)⟩
  have hpqΔ : α.diagonalCongruence β p q := diagonalCongruence_polyOp ht hab huv
  have hβ : β p.1.1 q.1.1 := Congruence.diagonalCongruence_le_comap_fstHom α β hpqΔ
  exact (hm.substructure α).shiftRel
    (ρ := Congruence.ker α.fstHom) (β := α.diagonalCongruence β) (γ := δ.comap α.sndHom)
    (Congruence.ker α.fstHom).refl (fun _ _ h ↦ (Congruence.ker α.fstHom).symm h)
    (fun s _ _ h ↦ (Congruence.ker α.fstHom).realize_term_equiv s h)
    hshift_inf
    (a := p) (b := α.diagEmbedding p.1.1) (c := α.diagEmbedding q.1.1) (d := q)
    rfl rfl (Congruence.diagonalCongruence_diagEmbedding hβ) hta hpqΔ

private def diagCommCongruence (hm : IsDayTermSeqOn L M m) (α β : L.Congruence M) :
    L.Congruence M where
  toSetoid :=
    { r := fun x y ↦ ∃ h : α x y, α.diagonalCongruence β (α.diagEmbedding x) ⟨(x, y), h⟩
      iseqv :=
        ⟨fun x ↦ ⟨α.refl x, (α.diagonalCongruence β).refl _⟩,
         fun {x y} ⟨hxy, hΔ⟩ ↦ ⟨α.symm hxy,
           hm.shift_ker_fstHom ((α.diagonalCongruence β).symm hΔ) rfl (α.refl y) (α.symm hxy)⟩,
         fun {x y z} ⟨hxy, h₁⟩ ⟨hyz, h₂⟩ ↦ ⟨α.trans hxy hyz,
           (α.diagonalCongruence β).trans h₁
             (hm.shift_ker_fstHom h₂ rfl hxy (α.trans hxy hyz))⟩⟩ }
  fun_equiv' {_} f {x y} hxy := by
    have hα : ∀ i, α (x i) (y i) := fun i ↦ (hxy i).1
    refine ⟨α.fun_equiv f hα, ?_⟩
    exact (α.diagonalCongruence β).fun_equiv f
      (x := fun i ↦ α.diagEmbedding (x i)) (y := fun i ↦ ⟨(x i, y i), hα i⟩) fun i ↦ (hxy i).2

private lemma commutator_eq_diagCommCongruence (hm : IsDayTermSeqOn L M m)
    (α β : L.Congruence M) : α.commutator β = hm.diagCommCongruence α β := by
  have hle : ∀ γ δ : L.Congruence M, γ.commutator δ ≤ hm.diagCommCongruence γ δ ∧
      hm.diagCommCongruence γ δ ≤ δ.commutator γ := fun γ δ ↦
    ⟨Congruence.commutator_le_of_centralizesMod
       (hm.centralizesMod_of_diagonalCongruence_le fun _ _ h hΔ ↦ ⟨h, hΔ⟩),
     fun x _ ⟨_, hΔ⟩ ↦
       rel_of_diagonalCongruence_of_centralizesMod (Congruence.centralizesMod_commutator δ γ)
         hΔ ((δ.commutator γ).refl x)⟩
  exact le_antisymm (hle α β).1 ((hle α β).2.trans ((hle β α).1.trans (hle β α).2))

/-- **Freese–McKenzie Commutator Symmetry**: under Day shifting terms `m`, `[α, β]_M = [β, α]_M`. -/
theorem commutator_comm (hm : IsDayTermSeqOn L M m) (α β : L.Congruence M) :
    α.commutator β = β.commutator α := by
  have hle : ∀ γ δ : L.Congruence M, γ.commutator δ ≤ δ.commutator γ := fun γ δ ↦ by
    rw [hm.commutator_eq_diagCommCongruence γ δ]
    intro x _ ⟨_, hΔ⟩
    exact rel_of_diagonalCongruence_of_centralizesMod (Congruence.centralizesMod_commutator δ γ)
      hΔ ((δ.commutator γ).refl x)
  exact le_antisymm (hle α β) (hle β α)

/-- **Freese–McKenzie Diagonal Representation of Centralization**: under Day shifting terms `m`,
`C(α, β; δ)` holds iff `((x, x), (x, y)) ∈ Δ_{α, β} → δ x y` for all `(x, y) ∈ α`. -/
theorem centralizesMod_iff_diagonalCongruence (hm : IsDayTermSeqOn L M m)
    {α β δ : L.Congruence M} :
    CentralizesMod L α β δ ↔
      ∀ ⦃x y : M⦄ (hxy : α x y),
        α.diagonalCongruence β (α.diagEmbedding x) ⟨(x, y), hxy⟩ → δ x y := by
  refine ⟨fun hC x y hxy hΔ ↦ ?_, hm.centralizesMod_of_diagonalCongruence_le⟩
  have hle : hm.diagCommCongruence α β ≤ δ :=
    (hm.commutator_eq_diagCommCongruence α β).symm.trans_le
      (Congruence.commutator_le_of_centralizesMod hC)
  exact hle ⟨hxy, hΔ⟩

/-- Under Day shifting terms `m`, `C(α, β; δ)` holds if and only if `[α, β]_M ≤ δ`. -/
theorem centralizesMod_iff_commutator_le (hm : IsDayTermSeqOn L M m)
    {α β δ : L.Congruence M} :
    CentralizesMod L α β δ ↔ α.commutator β ≤ δ := by
  rw [hm.centralizesMod_iff_diagonalCongruence, hm.commutator_eq_diagCommCongruence α β]
  exact ⟨fun h _ _ ⟨hxy, hΔ⟩ ↦ h hxy hΔ, fun h _ _ hxy hΔ ↦ h ⟨hxy, hΔ⟩⟩

/-- **Freese–McKenzie Diagonal Formula**: under Day shifting terms `m`, `(x, y) ∈ [α, β]_M` iff
`α x y` and `((x, x), (x, y)) ∈ Δ_{α, β}`. -/
theorem commutator_rel_iff_diagonalCongruence (hm : IsDayTermSeqOn L M m)
    {α β : L.Congruence M} {x y : M} :
    α.commutator β x y ↔
      ∃ hxy : α x y, α.diagonalCongruence β (α.diagEmbedding x) ⟨(x, y), hxy⟩ := by
  rw [hm.commutator_eq_diagCommCongruence α β]; rfl

/-- **Freese–McKenzie Pushforward Formula**: under Day shifting terms `m`,
`[α, β]_M = (π₂)_*(Δ_{α, β} ⊓ ker π₁)`. -/
theorem commutator_eq_map_snd_diagonalCongruence_inf_ker_fst (hm : IsDayTermSeqOn L M m)
    (α β : L.Congruence M) :
    α.commutator β = (α.diagonalCongruence β ⊓ Congruence.ker α.fstHom).map α.sndHom := by
  refine le_antisymm (fun x y hxy ↦ ?_) (Congruence.map_le_iff.mpr fun p q ⟨hΔ, hfst⟩ ↦ ?_)
  · obtain ⟨hα, hΔ⟩ := hm.commutator_rel_iff_diagonalCongruence.mp hxy
    exact Congruence.rel_map_of_rel (φ := α.sndHom)
      (c := α.diagonalCongruence β ⊓ Congruence.ker α.fstHom)
      (x := α.diagEmbedding x) (y := ⟨(x, y), hα⟩) ⟨hΔ, rfl⟩
  · have hfst' : p.1.1 = q.1.1 := hfst
    have hα : α p.1.2 q.1.2 := α.trans (α.symm (hfst' ▸ p.2)) q.2
    exact hm.commutator_rel_iff_diagonalCongruence.mpr
      ⟨hα, hm.shift_ker_fstHom hΔ hfst' (α.refl p.1.2) hα⟩

end IsDayTermSeqOn

/-- **Symmetry of Centralization**: under Day shifting terms `m`, `C(α, β; δ)` implies
`C(β, α; δ)`. -/
theorem CentralizesMod.symm {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} {α β δ : L.Congruence M}
    (h : CentralizesMod L α β δ) (hm : IsDayTermSeqOn L M m) : CentralizesMod L β α δ := by
  rw [hm.centralizesMod_iff_commutator_le, hm.commutator_comm]
  exact Congruence.commutator_le_of_centralizesMod h

namespace IsDayTermSeqOn

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
  {m : Fin (n + 1) → L.Term (Fin 4)}

/-- Right-argument complete join additivity for centralization under Day shifting terms `m`:
`C(α, ⨆ i, β i; δ) ↔ ∀ i, C(α, β i; δ)`. -/
theorem centralizesMod_iSup_right_iff (hm : IsDayTermSeqOn L M m) {ι : Sort*}
    {α : L.Congruence M} {β : ι → L.Congruence M} {δ : L.Congruence M} :
    CentralizesMod L α (⨆ i, β i : L.Congruence M) δ ↔ ∀ i, CentralizesMod L α (β i) δ :=
  ⟨fun h i ↦ (centralizesMod_iSup_left_iff.mp (h.symm hm) i).symm hm,
   fun h ↦ (centralizesMod_iSup_left_iff.mpr fun i ↦ (h i).symm hm).symm hm⟩

/-- Complete join-distributivity of the commutator in the right argument under Day terms `m`. -/
theorem commutator_iSup_right (hm : IsDayTermSeqOn L M m) {ι : Sort*}
    (α : L.Congruence M) (β : ι → L.Congruence M) :
    α.commutator (⨆ i, β i) = ⨆ i, α.commutator (β i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ Congruence.commutator_mono le_rfl (le_iSup β i))
  refine Congruence.commutator_le_of_centralizesMod
    (hm.centralizesMod_iSup_right_iff.mpr fun i ↦ ?_)
  exact hm.centralizesMod_iff_commutator_le.mpr (le_iSup (fun j ↦ α.commutator (β j)) i)

/-- Complete join-distributivity of the commutator in the left argument under Day terms `m`. -/
theorem commutator_iSup_left (hm : IsDayTermSeqOn L M m) {ι : Sort*}
    (α : ι → L.Congruence M) (β : L.Congruence M) :
    (⨆ i, α i).commutator β = ⨆ i, (α i).commutator β := by
  rw [hm.commutator_comm, hm.commutator_iSup_right]
  exact iSup_congr fun i ↦ hm.commutator_comm β (α i)

/-- Binary join-distributivity of the commutator in the right argument under Day terms `m`. -/
theorem commutator_sup_right (hm : IsDayTermSeqOn L M m) (α β₁ β₂ : L.Congruence M) :
    α.commutator (β₁ ⊔ β₂) = α.commutator β₁ ⊔ α.commutator β₂ := by
  have h := hm.commutator_iSup_right α (fun b : Bool ↦ bif b then β₁ else β₂)
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using h

/-- Binary join-distributivity of the commutator in the left argument under Day terms `m`. -/
theorem commutator_sup_left (hm : IsDayTermSeqOn L M m) (α₁ α₂ β : L.Congruence M) :
    (α₁ ⊔ α₂).commutator β = α₁.commutator β ⊔ α₂.commutator β := by
  rw [hm.commutator_comm, hm.commutator_sup_right, hm.commutator_comm β α₁,
    hm.commutator_comm β α₂]

/-- **Surjective Homomorphism Persistence (pullback form)**: for surjective `φ : M →[L] N` and Day
shifting terms `m` on `M`, `[α, β]_M ⊔ ker φ = φ*([φ_*(α ⊔ ker φ), φ_*(β ⊔ ker φ)]_N)`. -/
theorem commutator_sup_ker_eq_comap_of_surjective {N : Type w'} [L.Structure N]
    (hm : IsDayTermSeqOn L M m) {φ : M →[L] N} (hφ : Function.Surjective φ)
    (α β : L.Congruence M) :
    α.commutator β ⊔ Congruence.ker φ =
      (((α ⊔ Congruence.ker φ).map φ).commutator ((β ⊔ Congruence.ker φ).map φ)).comap φ := by
  let α' := α ⊔ Congruence.ker φ
  let β' := β ⊔ Congruence.ker φ
  let μ := α.commutator β ⊔ Congruence.ker φ
  have hμ_eq : α'.commutator β' ⊔ Congruence.ker φ = μ := by
    rw [hm.commutator_sup_left, hm.commutator_sup_right, hm.commutator_sup_right]
    refine le_antisymm ?_ (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right)
    exact sup_le (sup_le
      (sup_le le_sup_left ((Congruence.commutator_le_right _ _).trans le_sup_right))
      (sup_le ((Congruence.commutator_le_left _ _).trans le_sup_right)
        ((Congruence.commutator_le_left _ _).trans le_sup_right))) le_sup_right
  refine le_antisymm
    (sup_le ((Congruence.map_le_iff.mp (Congruence.map_commutator_le φ α β)).trans
      (Congruence.comap_mono φ (Congruence.commutator_mono (Congruence.map_mono φ le_sup_left)
        (Congruence.map_mono φ le_sup_left)))) (Congruence.ker_le_comap φ _)) ?_
  change ((α'.map φ).commutator (β'.map φ)).comap φ ≤ μ
  rw [← Congruence.comap_map_of_surjective_of_ker_le hφ (c := μ) le_sup_right]
  refine Congruence.comap_mono φ ?_
  let αB := α'.map φ
  let βB := β'.map φ
  have hmN : IsDayTermSeqOn L N m := hm.of_surjective hφ
  rw [← hmN.centralizesMod_iff_commutator_le, hmN.centralizesMod_iff_diagonalCongruence]
  intro u v huv hΔB
  let Φ : α'.substructure →[L] αB.substructure :=
    { toFun := fun p ↦ ⟨(φ p.1.1, φ p.1.2), Congruence.rel_map_of_rel p.2⟩
      map_fun' := fun f x ↦ Subtype.ext (Prod.ext (φ.map_fun f _) (φ.map_fun f _))
      map_rel' := fun r x hr ↦ ⟨φ.map_rel r _ hr.1, φ.map_rel r _ hr.2⟩ }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨x, y, rfl, rfl, hxy⟩ :=
      (Congruence.map_rel_of_surjective_of_ker_le hφ (c := α') le_sup_right).mp hab
    exact ⟨⟨(x, y), hxy⟩, rfl⟩
  have hΦ_map : (α'.diagonalCongruence β').map Φ = αB.diagonalCongruence βB := by
    rw [Congruence.diagonalCongruence_def, Congruence.diagonalCongruence_def,
      ← Congruence.map_comp, ← Congruence.map_comp]
    rfl
  obtain ⟨x, rfl⟩ := hφ u; obtain ⟨y, rfl⟩ := hφ v
  have hxy : α' x y := by
    have hcom : αB.comap φ x y := huv
    rwa [Congruence.comap_map_of_surjective_of_ker_le hφ le_sup_right] at hcom
  have hsup : (α'.diagonalCongruence β' ⊔ Congruence.ker Φ)
      (α'.diagEmbedding x) ⟨(x, y), hxy⟩ := by
    rw [← Congruence.comap_map_of_surjective hΦ_surj, hΦ_map]; exact hΔB
  have hC : CentralizesMod L β' α' μ :=
    (hm.centralizesMod_iff_commutator_le.mpr (hμ_eq ▸ le_sup_left)).symm hm
  have hμxy : μ x y := by
    have hrt := Congruence.sup_rel_iff_reflTransGen.mp hsup
    suffices ∀ q : α'.substructure,
        Relation.ReflTransGen (fun a b ↦ α'.diagonalCongruence β' a b ∨ Congruence.ker Φ a b)
          (α'.diagEmbedding x) q → μ q.1.1 q.1.2 from this ⟨(x, y), hxy⟩ hrt
    intro q hq
    induction hq with
    | refl => exact μ.refl x
    | tail _ hs ih =>
      rcases hs with hΔ' | hker
      · exact rel_of_diagonalCongruence_of_centralizesMod hC hΔ' ih
      · have hker₁ : Congruence.ker φ _ _ := congrArg (fun z : αB.substructure ↦ z.1.1) hker
        have hker₂ : Congruence.ker φ _ _ := congrArg (fun z : αB.substructure ↦ z.1.2) hker
        have hleμ : Congruence.ker φ ≤ μ := le_sup_right
        exact μ.trans (μ.symm (hleμ hker₁)) (μ.trans ih (hleμ hker₂))
  exact Congruence.rel_map_of_rel hμxy

/-- **Surjective Homomorphism Persistence (pushforward form)**: for surjective `φ : M →[L] N` and
Day terms `m` on `M`, `φ_*([α, β]_M ⊔ ker φ) = [φ_*(α ⊔ ker φ), φ_*(β ⊔ ker φ)]_N`. -/
theorem map_commutator_sup_ker_of_surjective {N : Type w'} [L.Structure N]
    (hm : IsDayTermSeqOn L M m) {φ : M →[L] N} (hφ : Function.Surjective φ)
    (α β : L.Congruence M) :
    (α.commutator β ⊔ Congruence.ker φ).map φ =
      ((α ⊔ Congruence.ker φ).map φ).commutator ((β ⊔ Congruence.ker φ).map φ) := by
  rw [hm.commutator_sup_ker_eq_comap_of_surjective hφ, Congruence.map_comap_of_surjective hφ]

/-- **Surjective Homomorphism Persistence (preimage form)**: for surjective `φ : M →[L] N`,
Day terms `m` on `M`, and `α', β' : L.Congruence N`,
`φ*([α', β']_N) = [φ*(α'), φ*(β')]_M ⊔ ker φ`. -/
theorem comap_commutator_of_surjective {N : Type w'} [L.Structure N]
    (hm : IsDayTermSeqOn L M m) {φ : M →[L] N} (hφ : Function.Surjective φ)
    (α' β' : L.Congruence N) :
    (α'.commutator β').comap φ = (α'.comap φ).commutator (β'.comap φ) ⊔ Congruence.ker φ := by
  have h := hm.commutator_sup_ker_eq_comap_of_surjective hφ (α'.comap φ) (β'.comap φ)
  simpa only [Congruence.map_sup_ker, Congruence.map_comap_of_surjective hφ] using h.symm

/-- Quotient commutator formula via `c.correspondence`:
`[(α ⊔ c)/c, (β ⊔ c)/c] = ([α, β] ⊔ c)/c`. -/
theorem correspondence_commutator_sup (hm : IsDayTermSeqOn L M m) (c α β : L.Congruence M) :
    (c.correspondence ⟨α ⊔ c, le_sup_right⟩).commutator (c.correspondence ⟨β ⊔ c, le_sup_right⟩) =
      c.correspondence ⟨α.commutator β ⊔ c, le_sup_right⟩ := by
  rw [Congruence.correspondence_apply_eq_map, Congruence.correspondence_apply_eq_map,
    Congruence.correspondence_apply_eq_map]
  have h := hm.map_commutator_sup_ker_of_surjective c.quotMk_surjective α β
  rw [c.ker_quotMk] at h
  exact h.symm

/-- Quotient commutator formula for congruences `α, β ≥ c`:
`[α/c, β/c] = ([α, β] ⊔ c)/c`. -/
theorem correspondence_commutator_of_le (hm : IsDayTermSeqOn L M m) {c α β : L.Congruence M}
    (hα : c ≤ α) (hβ : c ≤ β) :
    (c.correspondence ⟨α, hα⟩).commutator (c.correspondence ⟨β, hβ⟩) =
      c.correspondence ⟨α.commutator β ⊔ c, le_sup_right⟩ := by
  have h := hm.correspondence_commutator_sup c α β
  simpa only [sup_eq_left.mpr hα, sup_eq_left.mpr hβ] using h

end IsDayTermSeqOn

end ModularCommutatorCore

end FirstOrder.Language
