module

public import PaperLib.Combinatorics.IntegerTiling.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Translational Tilings, Character Spectra, and Fuglede's Conjecture on Abelian Groups

Foundational definitions and permanence properties of translational tiles, unitary complex
character spectra, spectral sets, subgroup annihilators, and Fuglede's spectral set conjecture on
commutative additive groups (`AddCommGroup G`, without requiring `[Finite G]` or `[DecidableEq G]`
in the predicate signatures):

1. **Translational tiles**: `PaperLib.AddCommGroup.IsTranslationalTile` models finite subsets
   $A \subseteq G$ admitting a translational complement $B \subseteq G$ ($A \oplus B = G$) via
   `AddSubgroup.IsComplement`, with cardinality divisibility, translation/isomorphism invariance,
   and `PaperLib.ZMod.isTranslationalTile_iff_exists_isTiling` bridging to `ZMod.IsTiling`.
2. **Unitary character spectra and spectral sets**: `PaperLib.AddCommGroup.IsCharSpectrum` and
   `PaperLib.AddCommGroup.IsSpectralSet` encode finite sets $\Lambda \subseteq \widehat{G}$ of
   unitary complex characters (`∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1`) orthogonal on $A$, with conjugate
   orthogonality (`PaperLib.AddChar.star_apply_eq_neg_apply_of_norm_eq_one`,
   `PaperLib.AddCommGroup.isCharSpectrum_iff_sum_mul_star`), linear independence and orthogonal
   basis characterization on $A \to \mathbb{C}$
   (`PaperLib.AddCommGroup.IsCharSpectrum.linearIndependent_restrict`,
   `PaperLib.AddCommGroup.isCharSpectrum_iff_span_restrict_eq_top`), shift invariance, and
   transport along `PaperLib.AddEquiv.dualAddEquiv`.
3. **Subgroup-complement spectrality**: `PaperLib.AddSubgroup.annihilatorFinset` constructs the
   finite annihilator $H^\perp \subseteq \widehat{G}$ of $H \le G$ and proves
   `PaperLib.AddCommGroup.isCharSpectrum_annihilatorFinset_of_isComplement` and
   `PaperLib.AddCommGroup.isSpectralSet_of_isComplement_addSubgroup`.
4. **Fuglede properties, cyclic Fuglede conjecture, and direct products**:
   `PaperLib.AddCommGroup.SpectralToTile`, `PaperLib.AddCommGroup.TileToSpectral`,
   `PaperLib.AddCommGroup.FugledeConjectureOn`,
   the open conjecture `PaperLib.ZMod.CyclicFugledeConjecture`, product duality
   `PaperLib.AddChar.prodAddEquiv`, product permanence, and propagation of `SpectralToTile`
   counterexamples (`PaperLib.AddCommGroup.IsTranslationalTile.of_prod_univ`,
   `PaperLib.AddCommGroup.not_spectralToTile_prod_of_left`).

## Main declarations

* `PaperLib.AddCommGroup.IsTranslationalTile`,
  `PaperLib.AddCommGroup.isTranslationalTile_iff_exists_finset`,
  `PaperLib.AddCommGroup.IsTranslationalTile.card_dvd`,
  `PaperLib.ZMod.isTranslationalTile_iff_exists_isTiling`.
* `PaperLib.AddEquiv.dualAddEquiv`, `PaperLib.AddChar.star_apply_eq_neg_apply_of_norm_eq_one`,
  `PaperLib.AddChar.star_apply_eq_neg_apply`, `PaperLib.AddCommGroup.IsCharSpectrum`,
  `PaperLib.AddCommGroup.isCharSpectrum_iff_sum_mul_star`,
  `PaperLib.AddCommGroup.IsCharSpectrum.linearIndependent_restrict`,
  `PaperLib.AddCommGroup.isCharSpectrum_iff_span_restrict_eq_top`,
  `PaperLib.AddCommGroup.IsSpectralSet`.
* `PaperLib.AddSubgroup.annihilatorFinset`, `PaperLib.AddSubgroup.mem_annihilatorFinset_iff`,
  `PaperLib.AddSubgroup.card_annihilatorFinset`,
  `PaperLib.AddCommGroup.isCharSpectrum_annihilatorFinset_of_isComplement`,
  `PaperLib.AddCommGroup.isSpectralSet_of_isComplement_addSubgroup`.
* `PaperLib.AddCommGroup.SpectralToTile`, `PaperLib.AddCommGroup.TileToSpectral`,
  `PaperLib.AddCommGroup.FugledeConjectureOn`, `PaperLib.ZMod.CyclicFugledeConjecture`,
  `PaperLib.AddChar.prodAddEquiv`,
  `PaperLib.AddCommGroup.IsTranslationalTile.prod`, `PaperLib.AddCommGroup.IsCharSpectrum.prod`,
  `PaperLib.AddCommGroup.IsSpectralSet.prod`,
  `PaperLib.AddCommGroup.IsTranslationalTile.of_prod_univ`,
  `PaperLib.AddCommGroup.isSpectralSet_and_not_isTranslationalTile_prod_univ`,
  `PaperLib.AddCommGroup.not_spectralToTile_prod_of_left`.
-/

public section

namespace PaperLib

open scoped Pointwise

namespace AddEquiv
section Dual

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The additive group isomorphism $\widehat{G} \simeq_+ \widehat{H}$ on complex additive characters
induced by $e : G \simeq_+ H$, sending $\chi$ to $\chi \circ e^{-1}$. -/
@[expose] def dualAddEquiv (e : G ≃+ H) : AddChar G ℂ ≃+ AddChar H ℂ where
  toFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom e.toAddMonoidHom
  left_inv χ := by ext g; simp
  right_inv ψ := by ext h; simp
  map_add' χ₁ χ₂ := by ext h; simp

theorem dualAddEquiv_def (e : G ≃+ H) (χ : AddChar G ℂ) :
    dualAddEquiv e χ = χ.compAddMonoidHom e.symm.toAddMonoidHom := rfl

@[simp, grind =]
theorem dualAddEquiv_apply (e : G ≃+ H) (χ : AddChar G ℂ) (h : H) :
    dualAddEquiv e χ h = χ (e.symm h) := rfl

@[simp, grind =]
theorem dualAddEquiv_symm_apply (e : G ≃+ H) (ψ : AddChar H ℂ) (g : G) :
    (dualAddEquiv e).symm ψ g = ψ (e g) := rfl

end Dual
end AddEquiv

namespace AddChar
open _root_.AddChar
section StarAndProd

/-- If a complex additive character $\chi : G \to \mathbb{C}^\times$ satisfies $|\chi(g)| = 1$ at
$g \in G$, then complex conjugation coincides with evaluating the negated character:
$\overline{\chi(g)} = (-\chi)(g) = \chi(-g)$. -/
theorem star_apply_eq_neg_apply_of_norm_eq_one {G : Type*} [AddCommGroup G]
    {χ : AddChar G ℂ} {g : G} (hχ : ‖χ g‖ = 1) : star (χ g) = (-χ) g := by
  have hmul : χ g * star (χ g) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hχ]; simp
  have hinv : χ g * (-χ) g = 1 := by
    rw [AddChar.neg_apply, ← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one]
  exact mul_left_cancel₀ (χ.val_isUnit g).ne_zero (hmul.trans hinv.symm)

/-- On a finite commutative additive group $G$, complex conjugation of a character value coincides
with evaluation of the negated character: $\overline{\chi(g)} = (-\chi)(g) = \chi(-g)$. -/
theorem star_apply_eq_neg_apply {G : Type*} [AddCommGroup G] [Finite G] (χ : AddChar G ℂ)
    (g : G) : star (χ g) = (-χ) g :=
  star_apply_eq_neg_apply_of_norm_eq_one (χ.norm_apply g)

/-- The canonical additive group isomorphism $\widehat{G} \times \widehat{H} \simeq_+
\widehat{G \times H}$ sending $(\chi, \psi)$ to $(g, h) \mapsto \chi(g)\psi(h)$, with inverse
restricting along the canonical inclusions of $G$ and $H$ into $G \times H$. -/
@[expose] def prodAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    AddChar G ℂ × AddChar H ℂ ≃+ AddChar (G × H) ℂ where
  toFun p := ⟨fun x ↦ p.1 x.1 * p.2 x.2, by simp,
    fun x y ↦ by simp [map_add_eq_mul, mul_mul_mul_comm]⟩
  invFun ξ := (ξ.compAddMonoidHom (.inl G H), ξ.compAddMonoidHom (.inr G H))
  left_inv p := by ext x <;> simp
  right_inv ξ := by
    ext ⟨g, h⟩
    simp only [compAddMonoidHom_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, coe_mk,
      ← ξ.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add]
  map_add' p q := by ext x; simp [mul_mul_mul_comm]

theorem prodAddEquiv_def {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : AddChar G ℂ × AddChar H ℂ) :
    prodAddEquiv p = ⟨fun x ↦ p.1 x.1 * p.2 x.2, by simp,
      fun x y ↦ by simp [map_add_eq_mul, mul_mul_mul_comm]⟩ := rfl

@[simp, grind =]
theorem prodAddEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : AddChar G ℂ × AddChar H ℂ) (x : G × H) :
    prodAddEquiv p x = p.1 x.1 * p.2 x.2 := rfl

@[simp, grind =]
theorem prodAddEquiv_symm_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ξ : AddChar (G × H) ℂ) :
    prodAddEquiv.symm ξ = (ξ.compAddMonoidHom (.inl G H), ξ.compAddMonoidHom (.inr G H)) := rfl

end StarAndProd
end AddChar

namespace AddSubgroup
section Annihilator

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The finite annihilator $H^\perp = \{\chi \in \widehat{G} : \forall h \in H,\, \chi(h) = 1\}$ of
an additive subgroup $H \le G$ in a finite commutative additive group, constructed by pulling back
all complex characters of the quotient group $G / H$ along `QuotientAddGroup.mk' H`. -/
@[expose] noncomputable def annihilatorFinset (H : AddSubgroup G) : Finset (AddChar G ℂ) :=
  (Finset.univ : Finset (AddChar (G ⧸ H) ℂ)).map
    ⟨fun ψ ↦ ψ.compAddMonoidHom (QuotientAddGroup.mk' H),
      AddChar.compAddMonoidHom_injective_left _ (QuotientAddGroup.mk'_surjective H)⟩

theorem annihilatorFinset_def (H : AddSubgroup G) :
    AddSubgroup.annihilatorFinset H =
      (Finset.univ : Finset (AddChar (G ⧸ H) ℂ)).map
        ⟨fun ψ ↦ ψ.compAddMonoidHom (QuotientAddGroup.mk' H),
          AddChar.compAddMonoidHom_injective_left _ (QuotientAddGroup.mk'_surjective H)⟩ := rfl

@[grind =]
theorem mem_annihilatorFinset_iff {H : AddSubgroup G} {χ : AddChar G ℂ} :
    χ ∈ AddSubgroup.annihilatorFinset H ↔ ∀ h ∈ H, χ h = 1 := by
  rw [annihilatorFinset_def, Finset.mem_map]
  refine ⟨?_, fun hH ↦ ?_⟩
  · rintro ⟨ψ, _, rfl⟩ h hh
    have hmk : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    simp [hmk]
  · have hker : H ≤ χ.toAddMonoidHom.ker := fun h hh ↦ by
      rw [AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply, hH h hh, ofMul_one]
    let ψ : AddChar (G ⧸ H) ℂ :=
      AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift H χ.toAddMonoidHom hker)
    exact ⟨ψ, Finset.mem_univ ψ, by ext g; rfl⟩

/-- The cardinality of `AddSubgroup.annihilatorFinset H` equals the subgroup index $[G : H]$. -/
@[simp]
theorem card_annihilatorFinset (H : AddSubgroup G) :
    (AddSubgroup.annihilatorFinset H).card = H.index := by
  let instFintypeQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  rw [annihilatorFinset_def, Finset.card_map, Finset.card_univ, AddChar.card_eq]
  exact (Nat.card_eq_fintype_card (α := G ⧸ H)).symm.trans rfl

end Annihilator
end AddSubgroup

namespace AddCommGroup
section TranslationalTile

variable {G : Type*} [AddCommGroup G]

/-- A finite subset $A \subseteq G$ of an abelian group is a **translational tile** if there exists
a subset $B \subseteq G$ such that $(a, b) \mapsto a + b$ is a bijection $A \times B \to G$
(`AddSubgroup.IsComplement (A : Set G) B`). -/
@[expose] def IsTranslationalTile (A : Finset G) : Prop :=
  ∃ B : Set G, AddSubgroup.IsComplement (A : Set G) B

theorem isTranslationalTile_def (A : Finset G) :
    IsTranslationalTile A = ∃ B : Set G, AddSubgroup.IsComplement (A : Set G) B := rfl

@[grind =]
theorem isTranslationalTile_iff {A : Finset G} :
    IsTranslationalTile A ↔ ∃ B : Set G, AddSubgroup.IsComplement (A : Set G) B := Iff.rfl

/-- On a finite abelian group $G$, `IsTranslationalTile A` holds if and only if $A$ admits a finite
tiling complement $B : \mathrm{Finset}\ G$. -/
theorem isTranslationalTile_iff_exists_finset [Finite G] {A : Finset G} :
    IsTranslationalTile A ↔ ∃ B : Finset G, AddSubgroup.IsComplement (A : Set G) (B : Set G) := by
  rw [isTranslationalTile_iff]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨B.toFinite.toFinset, by simpa using hB⟩, fun ⟨B, hB⟩ ↦ ⟨B, hB⟩⟩

@[simp]
theorem not_isTranslationalTile_empty : ¬ IsTranslationalTile (∅ : Finset G) := by
  rintro ⟨B, hB⟩; simp at hB

/-- Every translational tile $A \subseteq G$ is nonempty. -/
theorem IsTranslationalTile.nonempty {A : Finset G} (h : IsTranslationalTile A) : A.Nonempty := by
  rcases h with ⟨B, hB⟩; exact Finset.coe_nonempty.mp hB.nonempty_left

/-- In a finite abelian group $G$, the cardinality of any translational tile divides $|G|$. -/
theorem IsTranslationalTile.card_dvd [Fintype G] {A : Finset G} (h : IsTranslationalTile A) :
    A.card ∣ Fintype.card G := by
  obtain ⟨B, hB⟩ := isTranslationalTile_iff_exists_finset.mp h
  exact ⟨B.card, by simpa [Nat.card_eq_fintype_card] using hB.card_mul_card.symm⟩

/-- Every singleton $\{g\} \subseteq G$ is a translational tile (with complement $G$). -/
theorem isTranslationalTile_singleton (g : G) : IsTranslationalTile ({g} : Finset G) :=
  ⟨Set.univ, by simpa using AddSubgroup.isComplement_singleton_univ (g := g)⟩

/-- In a finite abelian group $G$, the whole group `Finset.univ` is a translational tile (with
complement $\{0\}$). -/
theorem isTranslationalTile_univ [Fintype G] : IsTranslationalTile (Finset.univ : Finset G) :=
  ⟨{0}, by simpa using AddSubgroup.isComplement_univ_singleton (g := (0 : G))⟩

/-- Translating a translational tile $A \subseteq G$ by $t \in G$ yields a translational tile. -/
theorem IsTranslationalTile.vadd [DecidableEq G] {A : Finset G} (h : IsTranslationalTile A)
    (t : G) : IsTranslationalTile (t +ᵥ A) := by
  rcases h with ⟨B, hB⟩
  refine ⟨B, AddSubgroup.isComplement_iff_existsUnique.mpr fun g ↦ ?_⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum, huniq⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp hB (-t + g)
  have hta : t + a ∈ ((t +ᵥ A : Finset G) : Set G) :=
    Finset.mem_coe.mpr (Finset.vadd_mem_vadd_finset ha)
  refine ⟨(⟨t + a, hta⟩, ⟨b, hb⟩), ?_, ?_⟩
  · dsimp only at hsum ⊢; rw [add_assoc, hsum, add_neg_cancel_left]
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hsum'
    rcases Finset.mem_vadd_finset.mp (Finset.mem_coe.mp ha') with ⟨a₀, ha₀, rfl⟩
    have hsum₀ : a₀ + b' = -t + g := by
      change t + a₀ + b' = g at hsum'; rw [← hsum', add_assoc, neg_add_cancel_left]
    rcases Prod.ext_iff.mp (huniq (⟨a₀, ha₀⟩, ⟨b', hb'⟩) hsum₀) with ⟨ha_eq, hb_eq⟩
    exact Prod.ext (Subtype.ext (congrArg (t + ·) (congrArg Subtype.val ha_eq))) hb_eq

@[simp, grind =]
theorem isTranslationalTile_vadd_iff [DecidableEq G] (t : G) (A : Finset G) :
    IsTranslationalTile (t +ᵥ A) ↔ IsTranslationalTile A :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd (-t), fun h ↦ h.vadd t⟩

/-- Translational tiles are preserved along additive group isomorphisms $e : G \simeq_+ H$. -/
theorem IsTranslationalTile.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {A : Finset G} (h : IsTranslationalTile A) :
    IsTranslationalTile (A.map (e : G ≃ H).toEmbedding) := by
  rcases h with ⟨B, hB⟩
  refine ⟨e '' B, AddSubgroup.isComplement_iff_existsUnique.mpr fun y ↦ ?_⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum, huniq⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp hB (e.symm y)
  have hea : e a ∈ ((A.map (e : G ≃ H).toEmbedding : Finset H) : Set H) :=
    Finset.mem_coe.mpr (Finset.mem_map_of_mem (e : G ≃ H).toEmbedding ha)
  refine ⟨(⟨e a, hea⟩, ⟨e b, Set.mem_image_of_mem e hb⟩), ?_, ?_⟩
  · dsimp only at hsum ⊢; rw [← map_add, hsum, e.apply_symm_apply]
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hsum'
    rcases Finset.mem_map.mp (Finset.mem_coe.mp ha') with ⟨a₀, ha₀, rfl⟩
    rcases hb' with ⟨b₀, hb₀, rfl⟩
    have hsum₀ : a₀ + b₀ = e.symm y :=
      e.injective (by rw [map_add, e.apply_symm_apply]; exact hsum')
    rcases Prod.ext_iff.mp (huniq (⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩) hsum₀) with ⟨ha_eq, hb_eq⟩
    exact Prod.ext (Subtype.ext (congrArg e (congrArg Subtype.val ha_eq)))
      (Subtype.ext (congrArg e (congrArg Subtype.val hb_eq)))

@[simp]
theorem isTranslationalTile_map_addEquiv_iff {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {A : Finset G} : IsTranslationalTile (A.map (e : G ≃ H).toEmbedding) ↔ IsTranslationalTile A :=
  ⟨fun h ↦ by simpa [Finset.map_map] using h.map_addEquiv e.symm,
   IsTranslationalTile.map_addEquiv e⟩

end TranslationalTile

section CharSpectrum

variable {G : Type*} [AddCommGroup G]

/-- A finite set of complex additive characters
$\Lambda \subseteq \mathrm{Hom}(G, \mathbb{C}^\times)$ is a **character spectrum** for a finite
subset $A \subseteq G$ if $A$ is nonempty, $|A| = |\Lambda|$, every $\chi \in \Lambda$ is unitary
(`∀ g : G, ‖χ g‖ = 1`), and distinct characters $\chi \ne \chi'$ in $\Lambda$ satisfy
$\sum_{a \in A} (\chi - \chi')(a) = 0$. -/
@[expose] def IsCharSpectrum (A : Finset G) (Λ : Finset (AddChar G ℂ)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧ (∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1) ∧
    ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0

theorem isCharSpectrum_def (A : Finset G) (Λ : Finset (AddChar G ℂ)) :
    IsCharSpectrum A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧ (∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1) ∧
        ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) := rfl

@[grind =]
theorem isCharSpectrum_iff {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧ (∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1) ∧
        ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0 := Iff.rfl

/-- If `IsCharSpectrum A Λ`, the spatial domain $A$ is nonempty. -/
theorem IsCharSpectrum.nonempty_left {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) : A.Nonempty := h.1

/-- If `IsCharSpectrum A Λ`, then $|A| = |\Lambda|$. -/
theorem IsCharSpectrum.card_eq {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) : A.card = Λ.card := h.2.1

/-- If `IsCharSpectrum A Λ`, the character spectrum $\Lambda$ is nonempty. -/
theorem IsCharSpectrum.nonempty_right {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) : Λ.Nonempty :=
  Finset.card_pos.mp (h.card_eq ▸ h.nonempty_left.card_pos)

/-- Every character $\chi \in \Lambda$ in a character spectrum is unitary on $G$. -/
theorem IsCharSpectrum.norm_apply {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) {χ : AddChar G ℂ} (hχ : χ ∈ Λ) (g : G) : ‖χ g‖ = 1 :=
  h.2.2.1 χ hχ g

/-- Orthogonality of distinct characters in a character spectrum: for $\chi, \chi' \in \Lambda$
with $\chi \ne \chi'$, $\sum_{a \in A} (\chi - \chi')(a) = 0$. -/
theorem IsCharSpectrum.sum_sub_eq_zero {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) {χ χ' : AddChar G ℂ} (hχ : χ ∈ Λ) (hχ' : χ' ∈ Λ) (hne : χ ≠ χ') :
    ∑ a ∈ A, (χ - χ') a = 0 := h.2.2.2 χ hχ χ' hχ' hne

/-- For any character $\chi$ and unitary character $\chi'$ on an abelian group $G$,
$\sum_{a \in A} (\chi - \chi')(a) = 0$ is equivalent to Hermitian orthogonality
$\sum_{a \in A} \chi(a) \overline{\chi'(a)} = 0$. -/
theorem sum_sub_eq_zero_iff_sum_mul_star {A : Finset G} {χ χ' : AddChar G ℂ}
    (hχ' : ∀ a ∈ A, ‖χ' a‖ = 1) :
    (∑ a ∈ A, (χ - χ') a = 0) ↔ (∑ a ∈ A, χ a * star (χ' a) = 0) := by
  have hcongr : ∑ a ∈ A, (χ - χ') a = ∑ a ∈ A, χ a * star (χ' a) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [sub_eq_add_neg, AddChar.add_apply,
        PaperLib.AddChar.star_apply_eq_neg_apply_of_norm_eq_one (hχ' a ha)]
  rw [hcongr]

/-- On a finite abelian group $G$, `∑ a ∈ A, (χ - χ') a = 0` is automatically equivalent to
Hermitian orthogonality `∑ a ∈ A, χ a * star (χ' a) = 0`. -/
theorem sum_sub_eq_zero_iff_sum_mul_star_of_finite [Finite G] {A : Finset G} {χ χ' : AddChar G ℂ} :
    (∑ a ∈ A, (χ - χ') a = 0) ↔ (∑ a ∈ A, χ a * star (χ' a) = 0) :=
  sum_sub_eq_zero_iff_sum_mul_star fun a _ ↦ χ'.norm_apply a

/-- Hermitian orthogonality of distinct characters in a character spectrum: for $\chi, \chi' \in
\Lambda$ with $\chi \ne \chi'$, $\sum_{a \in A} \chi(a) \overline{\chi'(a)} = 0$. -/
theorem IsCharSpectrum.sum_mul_star_eq_zero {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) {χ χ' : AddChar G ℂ} (hχ : χ ∈ Λ) (hχ' : χ' ∈ Λ) (hne : χ ≠ χ') :
    ∑ a ∈ A, χ a * star (χ' a) = 0 :=
  (sum_sub_eq_zero_iff_sum_mul_star fun a _ ↦ h.norm_apply hχ' a).mp
    (h.sum_sub_eq_zero hχ hχ' hne)

/-- On an arbitrary abelian group $G$, `IsCharSpectrum A Λ` is equivalent to $A$ being nonempty,
$|A| = |\Lambda|$, every $\chi \in \Lambda$ being unitary, and Hermitian orthogonality
$\sum_{a \in A} \chi(a) \overline{\chi'(a)} = 0$ for distinct $\chi, \chi' \in \Lambda$. -/
theorem isCharSpectrum_iff_sum_mul_star {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum A Λ ↔ A.Nonempty ∧ A.card = Λ.card ∧ (∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1) ∧
      ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, χ a * star (χ' a) = 0 := by
  rw [isCharSpectrum_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hu, ho⟩ ↦ ⟨hu, fun χ hχ χ' hχ' hne ↦
      (sum_sub_eq_zero_iff_sum_mul_star fun a _ ↦ hu χ' hχ' a).mp (ho χ hχ χ' hχ' hne)⟩,
     fun ⟨hu, ho⟩ ↦ ⟨hu, fun χ hχ χ' hχ' hne ↦
      (sum_sub_eq_zero_iff_sum_mul_star fun a _ ↦ hu χ' hχ' a).mpr (ho χ hχ χ' hχ' hne)⟩⟩

/-- On a finite abelian group $G$, unitarity holds automatically so `IsCharSpectrum A Λ` reduces
to `A.Nonempty`, `A.card = Λ.card`, and Hermitian orthogonality on distinct pairs. -/
theorem isCharSpectrum_iff_sum_mul_star_of_finite [Finite G] {A : Finset G}
    {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum A Λ ↔ A.Nonempty ∧ A.card = Λ.card ∧
      ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, χ a * star (χ' a) = 0 := by
  rw [isCharSpectrum_iff_sum_mul_star]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, ho⟩ ↦ ho, fun ho ↦ ⟨fun χ _ g ↦ χ.norm_apply g, ho⟩⟩

/-- On an arbitrary abelian group $G$, if $A \subseteq G$ is nonempty and $\Lambda$ is a finite
family of unitary characters pairwise orthogonal on $A$, then the restrictions $\{\chi|_A : \chi \in
\Lambda\}$ to $A \to \mathbb{C}$ are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_restrict_of_pairwise_orthogonal {A : Finset G}
    {Λ : Finset (AddChar G ℂ)} (hA : A.Nonempty) (hu : ∀ χ ∈ Λ, ∀ a ∈ A, ‖χ a‖ = 1)
    (ho : ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) :
    LinearIndependent ℂ (fun (χ : Λ) (a : A) ↦ χ.1 a.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc χ₀
  have hsum_zero : ∑ a ∈ A, (∑ χ : Λ, c χ * χ.1 a) * star (χ₀.1 a) = 0 := by
    rw [← Finset.sum_attach A]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    rw [ha, zero_mul]
  have hswap : (∑ a ∈ A, (∑ χ : Λ, c χ * χ.1 a) * star (χ₀.1 a)) =
      ∑ χ : Λ, c χ * ∑ a ∈ A, χ.1 a * star (χ₀.1 a) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun χ _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsingle : (∑ χ : Λ, c χ * ∑ a ∈ A, χ.1 a * star (χ₀.1 a)) =
      c χ₀ * ∑ a ∈ A, χ₀.1 a * star (χ₀.1 a) :=
    Finset.sum_eq_single χ₀ (fun χ _ hne ↦ by
      have hmul := (sum_sub_eq_zero_iff_sum_mul_star (hu χ₀.1 χ₀.2)).mp
        (ho χ.1 χ.2 χ₀.1 χ₀.2 (Subtype.coe_ne_coe.mpr hne))
      rw [hmul, mul_zero]) fun hnot ↦ absurd (Finset.mem_univ _) hnot
  have hdiag : (∑ a ∈ A, χ₀.1 a * star (χ₀.1 a)) = (A.card : ℂ) := by
    have hone : ∀ a ∈ A, χ₀.1 a * star (χ₀.1 a) = 1 := fun a ha ↦ by
      rw [Complex.star_def, Complex.mul_conj', hu χ₀.1 χ₀.2 a ha]; simp
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap, hsingle, hdiag] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_right (Nat.cast_ne_zero.mpr hA.card_pos.ne')

/-- For a nonempty $A \subseteq G$ and a pairwise orthogonal finite family $\Lambda$ of unitary
characters on $A$, the restriction map $\chi \mapsto \chi|_A$ from $\Lambda$ to $A \to \mathbb{C}$
is injective. -/
theorem injective_restrict_of_pairwise_orthogonal {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (hA : A.Nonempty) (hu : ∀ χ ∈ Λ, ∀ a ∈ A, ‖χ a‖ = 1)
    (ho : ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) :
    Function.Injective (fun (χ : Λ) (a : A) ↦ χ.1 a.1) :=
  (linearIndependent_restrict_of_pairwise_orthogonal hA hu ho).injective

/-- Bessel/dimension bound: a finite pairwise orthogonal family $\Lambda$ of unitary characters on a
nonempty finite subset $A \subseteq G$ satisfies $|\Lambda| \le |A|$. -/
theorem card_le_card_of_pairwise_orthogonal {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (hA : A.Nonempty) (hu : ∀ χ ∈ Λ, ∀ a ∈ A, ‖χ a‖ = 1)
    (ho : ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) : Λ.card ≤ A.card := by
  have hle := (linearIndependent_restrict_of_pairwise_orthogonal hA hu ho).fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hle

/-- Dimension-completeness criterion: for a nonempty finite subset $A \subseteq G$ and a finite
pairwise orthogonal family $\Lambda$ of unitary characters on $A$, $|A| = |\Lambda|$ holds if and
only if $\{\chi|_A : \chi \in \Lambda\}$ spans $A \to \mathbb{C}$ (equivalently, forms a complex
vector-space basis of $A \to \mathbb{C}$). -/
theorem card_eq_iff_span_restrict_eq_top_of_pairwise_orthogonal {A : Finset G}
    {Λ : Finset (AddChar G ℂ)} (hA : A.Nonempty) (hu : ∀ χ ∈ Λ, ∀ a ∈ A, ‖χ a‖ = 1)
    (ho : ∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) :
    A.card = Λ.card ↔ Submodule.span ℂ (Set.range (fun (χ : Λ) (a : A) ↦ χ.1 a.1)) = ⊤ := by
  have hli := linearIndependent_restrict_of_pairwise_orthogonal hA hu ho
  constructor
  · intro hcard
    apply hli.span_eq_top_of_card_eq_finrank'
    rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  · intro hspan
    let b : Module.Basis Λ ℂ (A → ℂ) := Module.Basis.mk hli hspan.ge
    have hfinrank : Module.finrank ℂ (A → ℂ) = Fintype.card Λ := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hfinrank
    exact hfinrank

/-- On an arbitrary abelian group $G$, the restrictions $\{\chi|_A : \chi \in \Lambda\}$ of a
character spectrum $\Lambda$ for $A$ to $A \to \mathbb{C}$ are linearly independent over
$\mathbb{C}$. -/
theorem IsCharSpectrum.linearIndependent_restrict {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) :
    LinearIndependent ℂ (fun (χ : Λ) (a : A) ↦ χ.1 a.1) :=
  linearIndependent_restrict_of_pairwise_orthogonal h.nonempty_left
    (fun _ hχ a _ ↦ h.norm_apply hχ a) fun _ hχ _ hχ' hne ↦ h.sum_sub_eq_zero hχ hχ' hne

/-- The restrictions $\{\chi|_A : \chi \in \Lambda\}$ of any character spectrum $\Lambda$ for $A$
span $A \to \mathbb{C}$ (and hence form an orthogonal basis of $\mathbb{C}^A$). -/
theorem IsCharSpectrum.span_restrict_eq_top {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) :
    Submodule.span ℂ (Set.range (fun (χ : Λ) (a : A) ↦ χ.1 a.1)) = ⊤ :=
  (card_eq_iff_span_restrict_eq_top_of_pairwise_orthogonal h.nonempty_left
    (fun _ hχ a _ ↦ h.norm_apply hχ a)
    fun _ hχ _ hχ' hne ↦ h.sum_sub_eq_zero hχ hχ' hne).mp h.card_eq

/-- Basis characterization of character spectra on an arbitrary abelian group $G$: `IsCharSpectrum
A Λ` holds if and only if $A$ is nonempty, every $\chi \in \Lambda$ is unitary, distinct elements of
$\Lambda$ are orthogonal on $A$, and $\{\chi|_A : \chi \in \Lambda\}$ spans $A \to \mathbb{C}$. -/
theorem isCharSpectrum_iff_span_restrict_eq_top {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum A Λ ↔ A.Nonempty ∧ (∀ χ ∈ Λ, ∀ g : G, ‖χ g‖ = 1) ∧
      (∀ χ ∈ Λ, ∀ χ' ∈ Λ, χ ≠ χ' → ∑ a ∈ A, (χ - χ') a = 0) ∧
      Submodule.span ℂ (Set.range (fun (χ : Λ) (a : A) ↦ χ.1 a.1)) = ⊤ := by
  refine ⟨fun h ↦ ⟨h.nonempty_left, h.2.2.1, h.2.2.2, h.span_restrict_eq_top⟩,
    fun ⟨hA, hu, ho, hspan⟩ ↦ ⟨hA, ?_, hu, ho⟩⟩
  exact (card_eq_iff_span_restrict_eq_top_of_pairwise_orthogonal hA
    (fun _ hχ a _ ↦ hu _ hχ a) ho).mpr hspan

/-- Any singleton $\{\chi\}$ of a unitary character $\chi : G \to \mathbb{T}$ is a character
spectrum for $\{g\}$. -/
theorem isCharSpectrum_singleton (g : G) (χ : AddChar G ℂ) (hχ : ∀ x : G, ‖χ x‖ = 1) :
    IsCharSpectrum ({g} : Finset G) ({χ} : Finset (AddChar G ℂ)) := by
  refine ⟨Finset.singleton_nonempty g, by simp, fun χ' hχ' x ↦ ?_, fun χ₁ hχ₁ χ₂ hχ₂ hne ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hχ']; exact hχ x
  · rw [Finset.mem_singleton] at hχ₁ hχ₂; exact absurd (hχ₁.trans hχ₂.symm) hne

/-- On a finite abelian group $G$, `Finset.univ : Finset (AddChar G ℂ)` is a character spectrum for
`Finset.univ : Finset G`. -/
theorem isCharSpectrum_univ [Fintype G] :
    IsCharSpectrum (Finset.univ : Finset G) (Finset.univ : Finset (AddChar G ℂ)) :=
  ⟨Finset.univ_nonempty, by simp [AddChar.card_eq], fun χ _ g ↦ χ.norm_apply g,
    fun _ _ _ _ hne ↦ AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩

/-- Spatial translation invariance: translating $A$ by $t \in G$ preserves `IsCharSpectrum A Λ`. -/
theorem IsCharSpectrum.vadd_left [DecidableEq G] {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) (t : G) : IsCharSpectrum (t +ᵥ A) Λ := by
  have hinj : Function.Injective (fun x : G ↦ t +ᵥ x) := fun _ _ heq ↦ add_left_cancel heq
  refine ⟨h.nonempty_left.vadd_finset, ?_, h.2.2.1, fun χ hχ χ' hχ' hne ↦ ?_⟩
  · rw [Finset.vadd_finset_def, Finset.card_image_of_injective A hinj, h.card_eq]
  · rw [Finset.vadd_finset_def, Finset.sum_image fun _ _ _ _ heq ↦ hinj heq]
    simp_rw [vadd_eq_add, (χ - χ').map_add_eq_mul, ← Finset.mul_sum,
      h.sum_sub_eq_zero hχ hχ' hne, mul_zero]

@[simp]
theorem isCharSpectrum_vadd_left_iff [DecidableEq G] (t : G) (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) : IsCharSpectrum (t +ᵥ A) Λ ↔ IsCharSpectrum A Λ :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-t), fun h ↦ h.vadd_left t⟩

/-- Frequency-translation invariance: translating $\Lambda$ by a unitary character $\psi$ preserves
`IsCharSpectrum A Λ`. -/
theorem IsCharSpectrum.vadd_right {A : Finset G} {Λ : Finset (AddChar G ℂ)}
    (h : IsCharSpectrum A Λ) (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) :
    IsCharSpectrum A (ψ +ᵥ Λ) := by
  have hinj : Function.Injective (fun x : AddChar G ℂ ↦ ψ +ᵥ x) := fun _ _ heq ↦ add_left_cancel heq
  refine ⟨h.nonempty_left, ?_, fun χ₁ hχ₁ g ↦ ?_, fun χ₁ hχ₁ χ₂ hχ₂ hne ↦ ?_⟩
  · rw [Finset.vadd_finset_def, Finset.card_image_of_injective Λ hinj, h.card_eq]
  · rcases Finset.mem_vadd_finset.mp hχ₁ with ⟨ξ, hξ, rfl⟩
    change ‖(ψ + ξ) g‖ = 1
    rw [AddChar.add_apply, norm_mul, hψ g, h.norm_apply hξ g, mul_one]
  · rcases Finset.mem_vadd_finset.mp hχ₁ with ⟨ξ₁, hξ₁, rfl⟩
    rcases Finset.mem_vadd_finset.mp hχ₂ with ⟨ξ₂, hξ₂, rfl⟩
    change ∑ a ∈ A, ((ψ + ξ₁) - (ψ + ξ₂)) a = 0
    rw [add_sub_add_left_eq_sub]
    exact h.sum_sub_eq_zero hξ₁ hξ₂ fun heq ↦ hne (congrArg (ψ + ·) heq)

@[simp]
theorem isCharSpectrum_vadd_right_iff {ψ : AddChar G ℂ} (hψ : ∀ g : G, ‖ψ g‖ = 1) (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) : IsCharSpectrum A (ψ +ᵥ Λ) ↔ IsCharSpectrum A Λ := by
  have hneg : ∀ g : G, ‖(-ψ) g‖ = 1 := fun g ↦ by
    rw [← PaperLib.AddChar.star_apply_eq_neg_apply_of_norm_eq_one (hψ g), norm_star, hψ g]
  exact ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-ψ) hneg,
    fun h ↦ h.vadd_right ψ hψ⟩

/-- Character spectra transport along an additive group isomorphism $e : G \simeq_+ H$ and its dual
character isomorphism `dualAddEquiv e`. -/
theorem IsCharSpectrum.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) {A : Finset G}
    {Λ : Finset (AddChar G ℂ)} (h : IsCharSpectrum A Λ) :
    IsCharSpectrum (A.map (e : G ≃ H).toEmbedding)
      (Λ.map (AddEquiv.dualAddEquiv e : AddChar G ℂ ≃ AddChar H ℂ).toEmbedding) := by
  refine ⟨h.nonempty_left.map, by simp [h.card_eq], fun ψ hψ b ↦ ?_,
    fun ψ₁ hψ₁ ψ₂ hψ₂ hne ↦ ?_⟩
  · rcases Finset.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
    exact h.norm_apply hχ (e.symm b)
  · rcases Finset.mem_map.mp hψ₁ with ⟨χ₁, hχ₁, rfl⟩
    rcases Finset.mem_map.mp hψ₂ with ⟨χ₂, hχ₂, rfl⟩
    have hχ_ne : χ₁ ≠ χ₂ :=
      fun heq ↦ hne (congrArg (AddEquiv.dualAddEquiv e : AddChar G ℂ ≃ AddChar H ℂ).toEmbedding heq)
    change ∑ b ∈ A.map (e : G ≃ H).toEmbedding,
      (AddEquiv.dualAddEquiv e χ₁ - AddEquiv.dualAddEquiv e χ₂) b = 0
    rw [← map_sub, Finset.sum_map]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (h.sum_sub_eq_zero hχ₁ hχ₂ hχ_ne)
    change (χ₁ - χ₂) (e.symm (e a)) = (χ₁ - χ₂) a
    rw [e.symm_apply_apply]

@[simp]
theorem isCharSpectrum_map_addEquiv_iff {H : Type*} [AddCommGroup H] (e : G ≃+ H) {A : Finset G}
    {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum (A.map (e : G ≃ H).toEmbedding)
        (Λ.map (AddEquiv.dualAddEquiv e : AddChar G ℂ ≃ AddChar H ℂ).toEmbedding) ↔
      IsCharSpectrum A Λ := by
  refine ⟨fun h ↦ ?_, IsCharSpectrum.map_addEquiv e⟩
  have h' := h.map_addEquiv e.symm
  have hA : (A.map (e : G ≃ H).toEmbedding).map (e.symm : H ≃ G).toEmbedding = A := by ext g; simp
  have hΛ :
      (Λ.map (AddEquiv.dualAddEquiv e : AddChar G ℂ ≃ AddChar H ℂ).toEmbedding).map
        (AddEquiv.dualAddEquiv e.symm : AddChar H ℂ ≃ AddChar G ℂ).toEmbedding = Λ := by
    ext χ; simp only [Finset.mem_map]
    refine ⟨?_, fun hχ ↦ ⟨AddEquiv.dualAddEquiv e χ, ⟨χ, hχ, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨χ₀, hχ₀, rfl⟩, rfl⟩
      convert hχ₀; ext x; change χ₀ (e.symm (e x)) = χ₀ x; rw [e.symm_apply_apply]
    · ext x; change χ (e.symm (e x)) = χ x; rw [e.symm_apply_apply]
  rwa [hA, hΛ] at h'

/-- A finite subset $A \subseteq G$ of an abelian group is a **spectral set** if it admits a
character spectrum $\Lambda \subseteq \widehat{G}$ satisfying `IsCharSpectrum A Λ`. -/
@[expose] def IsSpectralSet (A : Finset G) : Prop :=
  ∃ Λ : Finset (AddChar G ℂ), IsCharSpectrum A Λ

theorem isSpectralSet_def (A : Finset G) :
    IsSpectralSet A = ∃ Λ : Finset (AddChar G ℂ), IsCharSpectrum A Λ := rfl

@[grind =]
theorem isSpectralSet_iff {A : Finset G} :
    IsSpectralSet A ↔ ∃ Λ : Finset (AddChar G ℂ), IsCharSpectrum A Λ := Iff.rfl

@[simp]
theorem not_isSpectralSet_empty : ¬ IsSpectralSet (∅ : Finset G) := by
  rintro ⟨Λ, h⟩; exact Finset.not_nonempty_empty h.nonempty_left

/-- Every spectral set $A \subseteq G$ is nonempty. -/
theorem IsSpectralSet.nonempty {A : Finset G} (h : IsSpectralSet A) : A.Nonempty := by
  rcases h with ⟨Λ, hΛ⟩; exact hΛ.nonempty_left

/-- Every singleton $\{g\} \subseteq G$ is a spectral set. -/
theorem isSpectralSet_singleton (g : G) : IsSpectralSet ({g} : Finset G) :=
  ⟨{0}, isCharSpectrum_singleton g 0 fun _ ↦ by simp⟩

/-- In a finite abelian group $G$, the whole group `Finset.univ` is a spectral set. -/
theorem isSpectralSet_univ [Fintype G] : IsSpectralSet (Finset.univ : Finset G) :=
  ⟨Finset.univ, isCharSpectrum_univ⟩

/-- Translating a spectral set $A \subseteq G$ by $t \in G$ yields a spectral set. -/
theorem IsSpectralSet.vadd [DecidableEq G] {A : Finset G} (h : IsSpectralSet A) (t : G) :
    IsSpectralSet (t +ᵥ A) := by
  rcases h with ⟨Λ, hΛ⟩; exact ⟨Λ, hΛ.vadd_left t⟩

@[simp]
theorem isSpectralSet_vadd_iff [DecidableEq G] (t : G) (A : Finset G) :
    IsSpectralSet (t +ᵥ A) ↔ IsSpectralSet A := by
  simp_rw [isSpectralSet_iff, isCharSpectrum_vadd_left_iff]

/-- Spectral sets are preserved along additive group isomorphisms $e : G \simeq_+ H$. -/
theorem IsSpectralSet.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) {A : Finset G}
    (h : IsSpectralSet A) : IsSpectralSet (A.map (e : G ≃ H).toEmbedding) := by
  rcases h with ⟨Λ, hΛ⟩
  exact ⟨Λ.map (AddEquiv.dualAddEquiv e : AddChar G ℂ ≃ AddChar H ℂ).toEmbedding,
    hΛ.map_addEquiv e⟩

@[simp]
theorem isSpectralSet_map_addEquiv_iff {H : Type*} [AddCommGroup H] (e : G ≃+ H) {A : Finset G} :
    IsSpectralSet (A.map (e : G ≃ H).toEmbedding) ↔ IsSpectralSet A :=
  ⟨fun h ↦ by simpa [Finset.map_map] using h.map_addEquiv e.symm, IsSpectralSet.map_addEquiv e⟩

end CharSpectrum

section SubgroupComplement

/-- If $A \subseteq G$ is a transversal (`AddSubgroup.IsComplement (A : Set G) (H : Set G)`) of an
additive subgroup $H \le G$ in a finite abelian group $G$, then the annihilator
`AddSubgroup.annihilatorFinset H` is a character spectrum for $A$. -/
theorem isCharSpectrum_annihilatorFinset_of_isComplement {G : Type*} [AddCommGroup G] [Finite G]
    {A : Finset G} {H : AddSubgroup G}
    (h : AddSubgroup.IsComplement (A : Set G) (H : Set G)) :
    IsCharSpectrum A (AddSubgroup.annihilatorFinset H) := by
  have hne : A.Nonempty := Finset.coe_nonempty.mp h.nonempty_left
  have hcard : A.card = (AddSubgroup.annihilatorFinset H).card := by
    have hA : A.card = H.index := by simpa using h.card_left
    rw [hA, AddSubgroup.card_annihilatorFinset H]
  refine ⟨hne, hcard, fun χ _ g ↦ χ.norm_apply g, fun χ₁ hχ₁ χ₂ hχ₂ hne_χ ↦ ?_⟩
  rw [AddSubgroup.annihilatorFinset_def, Finset.mem_map] at hχ₁ hχ₂
  rcases hχ₁ with ⟨ψ₁, _, rfl⟩
  rcases hχ₂ with ⟨ψ₂, _, rfl⟩
  have hψ_ne : ψ₁ ≠ ψ₂ := fun heq ↦ hne_χ (by rw [heq])
  have hbij : Function.Bijective ((A : Set G).domRestrict (QuotientAddGroup.mk : G → G ⧸ H)) :=
    AddSubgroup.isComplement_addSubgroup_right_iff_bijective.mp h
  let instFintypeQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  change (∑ a ∈ A, (ψ₁.compAddMonoidHom (QuotientAddGroup.mk' H) -
      ψ₂.compAddMonoidHom (QuotientAddGroup.mk' H)) a) = 0
  have hsum_congr : (∑ a ∈ A, (ψ₁.compAddMonoidHom (QuotientAddGroup.mk' H) -
      ψ₂.compAddMonoidHom (QuotientAddGroup.mk' H)) a) =
      ∑ a ∈ A, (ψ₁ - ψ₂) (QuotientAddGroup.mk a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [AddChar.sub_apply, AddChar.sub_apply, AddChar.compAddMonoidHom_apply,
        AddChar.compAddMonoidHom_apply, map_neg]; rfl
  rw [hsum_congr, ← Finset.sum_attach A]
  have hsum_eq : (∑ a ∈ A.attach, (ψ₁ - ψ₂) (QuotientAddGroup.mk a.1)) = ∑ q : G ⧸ H, (ψ₁ - ψ₂) q :=
    Fintype.sum_bijective (fun a : {x // x ∈ A} ↦ (QuotientAddGroup.mk a.1 : G ⧸ H))
      ⟨fun a₁ a₂ heq ↦ Subtype.ext (congrArg Subtype.val
        (hbij.1 (a₁ := ⟨a₁.1, a₁.2⟩) (a₂ := ⟨a₂.1, a₂.2⟩) heq)),
       fun q ↦ let ⟨⟨a, ha⟩, hqa⟩ := hbij.2 q; ⟨⟨a, ha⟩, hqa⟩⟩ _ _ fun _ ↦ rfl
  rw [hsum_eq]
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr hψ_ne)

/-- Every finite transversal $A \subseteq G$ of an additive subgroup $H \le G$ in a finite abelian
group $G$ is a spectral set. -/
theorem isSpectralSet_of_isComplement_addSubgroup {G : Type*} [AddCommGroup G] [Finite G]
    {A : Finset G} {H : AddSubgroup G}
    (h : AddSubgroup.IsComplement (A : Set G) (H : Set G)) : IsSpectralSet A :=
  ⟨AddSubgroup.annihilatorFinset H, isCharSpectrum_annihilatorFinset_of_isComplement h⟩

end SubgroupComplement

section FugledeProperties

/-- The **spectral-to-tile** direction of Fuglede's conjecture on an abelian group $G$: every
finite spectral set $A \subseteq G$ is a translational tile. -/
@[expose] def SpectralToTile (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, IsSpectralSet A → IsTranslationalTile A

theorem spectralToTile_def (G : Type*) [AddCommGroup G] :
    SpectralToTile G = ∀ A : Finset G, IsSpectralSet A → IsTranslationalTile A := rfl

@[grind =]
theorem spectralToTile_iff {G : Type*} [AddCommGroup G] :
    SpectralToTile G ↔ ∀ A : Finset G, IsSpectralSet A → IsTranslationalTile A := Iff.rfl

/-- The **tile-to-spectral** direction of Fuglede's conjecture on an abelian group $G$: every
finite translational tile $A \subseteq G$ is a spectral set. -/
@[expose] def TileToSpectral (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, IsTranslationalTile A → IsSpectralSet A

theorem tileToSpectral_def (G : Type*) [AddCommGroup G] :
    TileToSpectral G = ∀ A : Finset G, IsTranslationalTile A → IsSpectralSet A := rfl

@[grind =]
theorem tileToSpectral_iff {G : Type*} [AddCommGroup G] :
    TileToSpectral G ↔ ∀ A : Finset G, IsTranslationalTile A → IsSpectralSet A := Iff.rfl

/-- **Fuglede's conjecture** on an abelian group $G$ (for finite subsets): a finite subset
$A \subseteq G$ is spectral if and only if $A$ is a translational tile. -/
@[expose] def FugledeConjectureOn (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, IsSpectralSet A ↔ IsTranslationalTile A

theorem fugledeConjectureOn_def (G : Type*) [AddCommGroup G] :
    FugledeConjectureOn G = ∀ A : Finset G, IsSpectralSet A ↔ IsTranslationalTile A := rfl

@[grind =]
theorem fugledeConjectureOn_iff {G : Type*} [AddCommGroup G] :
    FugledeConjectureOn G ↔ ∀ A : Finset G, IsSpectralSet A ↔ IsTranslationalTile A := Iff.rfl

/-- `FugledeConjectureOn G` is equivalent to `SpectralToTile G ∧ TileToSpectral G`. -/
theorem fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral {G : Type*} [AddCommGroup G] :
    FugledeConjectureOn G ↔ SpectralToTile G ∧ TileToSpectral G := by
  rw [fugledeConjectureOn_iff, spectralToTile_iff, tileToSpectral_iff]
  exact ⟨fun h ↦ ⟨fun A hA ↦ (h A).mp hA, fun A hA ↦ (h A).mpr hA⟩,
    fun ⟨h₁, h₂⟩ A ↦ ⟨h₁ A, h₂ A⟩⟩

/-- Projection from `FugledeConjectureOn G` to `SpectralToTile G`. -/
theorem FugledeConjectureOn.spectralToTile {G : Type*} [AddCommGroup G]
    (h : FugledeConjectureOn G) : SpectralToTile G :=
  (fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral.mp h).1

/-- Projection from `FugledeConjectureOn G` to `TileToSpectral G`. -/
theorem FugledeConjectureOn.tileToSpectral {G : Type*} [AddCommGroup G]
    (h : FugledeConjectureOn G) : TileToSpectral G :=
  (fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral.mp h).2

/-- Every subsingleton abelian group satisfies `SpectralToTile`. -/
theorem spectralToTile_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G] :
    SpectralToTile G := fun A hA ↦ by
  obtain ⟨g, hg⟩ := hA.nonempty
  rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hg, fun x _ ↦ Subsingleton.elim x g⟩]
  exact isTranslationalTile_singleton g

/-- Every subsingleton abelian group satisfies `TileToSpectral`. -/
theorem tileToSpectral_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G] :
    TileToSpectral G := fun A hA ↦ by
  obtain ⟨g, hg⟩ := hA.nonempty
  rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hg, fun x _ ↦ Subsingleton.elim x g⟩]
  exact isSpectralSet_singleton g

/-- Every subsingleton abelian group satisfies `FugledeConjectureOn`. -/
theorem fugledeConjectureOn_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G] :
    FugledeConjectureOn G :=
  fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral.mpr
    ⟨spectralToTile_of_subsingleton, tileToSpectral_of_subsingleton⟩

end FugledeProperties

section DirectProduct

/-- Product permanence of translational tiles: if $A_1 \subseteq G$ and $A_2 \subseteq H$ are
translational tiles, then $A_1 \times A_2 \subseteq G \times H$ is a translational tile. -/
theorem IsTranslationalTile.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A₁ : Finset G}
    {A₂ : Finset H} (h₁ : IsTranslationalTile A₁) (h₂ : IsTranslationalTile A₂) :
    IsTranslationalTile (A₁ ×ˢ A₂) := by
  rcases h₁ with ⟨B₁, hB₁⟩; rcases h₂ with ⟨B₂, hB₂⟩
  refine ⟨B₁ ×ˢ B₂, AddSubgroup.isComplement_iff_existsUnique.mpr fun ⟨g, h⟩ ↦ ?_⟩
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩, hsum₁, huniq₁⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp hB₁ g
  obtain ⟨⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩, hsum₂, huniq₂⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp hB₂ h
  refine ⟨(⟨(a₁, a₂), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha₁, ha₂⟩)⟩,
      ⟨(b₁, b₂), ⟨hb₁, hb₂⟩⟩), Prod.ext hsum₁ hsum₂, ?_⟩
  rintro ⟨⟨⟨a₁', a₂'⟩, ha'⟩, ⟨⟨b₁', b₂'⟩, ⟨hb₁', hb₂'⟩⟩⟩ hsum'
  rcases Finset.mem_product.mp (Finset.mem_coe.mp ha') with ⟨ha₁', ha₂'⟩
  rcases Prod.ext_iff.mp hsum' with ⟨hs₁, hs₂⟩
  rcases Prod.ext_iff.mp (huniq₁ (⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩) hs₁) with ⟨heq_a₁, heq_b₁⟩
  rcases Prod.ext_iff.mp (huniq₂ (⟨a₂', ha₂'⟩, ⟨b₂', hb₂'⟩) hs₂) with ⟨heq_a₂, heq_b₂⟩
  exact Prod.ext
    (Subtype.ext (Prod.ext (congrArg Subtype.val heq_a₁) (congrArg Subtype.val heq_a₂)))
    (Subtype.ext (Prod.ext (congrArg Subtype.val heq_b₁) (congrArg Subtype.val heq_b₂)))

/-- Product permanence of character spectra: if $\Lambda_1$ is a character spectrum for $A_1$ in $G$
and $\Lambda_2$ is a character spectrum for $A_2$ in $H$, then the image of
$\Lambda_1 \times \Lambda_2$ under `PaperLib.AddChar.prodAddEquiv` is a character spectrum for
$A_1 \times A_2$ in $G \times H$. -/
theorem IsCharSpectrum.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A₁ : Finset G}
    {Λ₁ : Finset (AddChar G ℂ)} {A₂ : Finset H} {Λ₂ : Finset (AddChar H ℂ)}
    (h₁ : IsCharSpectrum A₁ Λ₁) (h₂ : IsCharSpectrum A₂ Λ₂) :
    IsCharSpectrum (A₁ ×ˢ A₂) ((Λ₁ ×ˢ Λ₂).map AddChar.prodAddEquiv.toEmbedding) := by
  refine ⟨h₁.nonempty_left.product h₂.nonempty_left,
    by simp [Finset.card_product, h₁.card_eq, h₂.card_eq], fun ξ hξ x ↦ ?_,
    fun ξ hξ ξ' hξ' hne ↦ ?_⟩
  · rcases Finset.mem_map.mp hξ with ⟨⟨χ₁, χ₂⟩, hχ, rfl⟩
    rcases Finset.mem_product.mp hχ with ⟨hχ₁, hχ₂⟩
    change ‖χ₁ x.1 * χ₂ x.2‖ = 1
    rw [norm_mul, h₁.norm_apply hχ₁ x.1, h₂.norm_apply hχ₂ x.2, mul_one]
  · rcases Finset.mem_map.mp hξ with ⟨⟨χ₁, χ₂⟩, hχ, rfl⟩
    rcases Finset.mem_map.mp hξ' with ⟨⟨χ₁', χ₂'⟩, hχ', rfl⟩
    rcases Finset.mem_product.mp hχ with ⟨hχ₁, hχ₂⟩
    rcases Finset.mem_product.mp hχ' with ⟨hχ₁', hχ₂'⟩
    have hp_ne : (χ₁, χ₂) ≠ (χ₁', χ₂') := fun heq ↦
      hne (congrArg AddChar.prodAddEquiv.toEmbedding heq)
    change ∑ x ∈ A₁ ×ˢ A₂, (AddChar.prodAddEquiv (χ₁, χ₂) - AddChar.prodAddEquiv (χ₁', χ₂')) x = 0
    rw [← map_sub]
    have hprod_sum : (∑ x ∈ A₁ ×ˢ A₂, AddChar.prodAddEquiv ((χ₁, χ₂) - (χ₁', χ₂')) x) =
        (∑ a₁ ∈ A₁, (χ₁ - χ₁') a₁) * ∑ a₂ ∈ A₂, (χ₂ - χ₂') a₂ := by
      rw [Finset.sum_mul_sum, Finset.sum_product]; rfl
    rw [hprod_sum]
    by_cases hne₁ : χ₁ = χ₁'
    · subst hne₁; rw [h₂.sum_sub_eq_zero hχ₂ hχ₂' (fun heq ↦ hp_ne (Prod.ext rfl heq)), mul_zero]
    · rw [h₁.sum_sub_eq_zero hχ₁ hχ₁' hne₁, zero_mul]

/-- Product permanence of spectral sets: if $A_1 \subseteq G$ and $A_2 \subseteq H$ are spectral
sets, then $A_1 \times A_2 \subseteq G \times H$ is a spectral set. -/
theorem IsSpectralSet.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A₁ : Finset G}
    {A₂ : Finset H} (h₁ : IsSpectralSet A₁) (h₂ : IsSpectralSet A₂) :
    IsSpectralSet (A₁ ×ˢ A₂) := by
  rcases h₁ with ⟨Λ₁, h₁⟩; rcases h₂ with ⟨Λ₂, h₂⟩
  exact ⟨(Λ₁ ×ˢ Λ₂).map AddChar.prodAddEquiv.toEmbedding, h₁.prod h₂⟩

/-- Projection of cylindrical tilings: if $H$ is a finite abelian group and
$E \times H \subseteq G \times H$ is a translational tile, then $E \subseteq G$ is a translational
tile (with complement $\mathrm{fst}(B)$ for any tiling complement $B$ of $E \times H$). -/
theorem IsTranslationalTile.of_prod_univ {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype H] {E : Finset G} (h : IsTranslationalTile (E ×ˢ (Finset.univ : Finset H))) :
    IsTranslationalTile E := by
  rcases h with ⟨B, hB⟩
  refine ⟨Prod.fst '' B, AddSubgroup.isComplement_iff_existsUnique.mpr fun g ↦ ?_⟩
  obtain ⟨⟨⟨⟨e, _⟩, he⟩, ⟨⟨t, h₁⟩, hb⟩⟩, hsum, _⟩ :=
    AddSubgroup.isComplement_iff_existsUnique.mp hB (g, 0)
  rcases Finset.mem_product.mp (Finset.mem_coe.mp he) with ⟨heE, _⟩
  have hsum_fst : e + t = g := (Prod.ext_iff.mp hsum).1
  refine ⟨(⟨e, heE⟩, ⟨t, ⟨(t, h₁), hb, rfl⟩⟩), hsum_fst, ?_⟩
  rintro ⟨⟨e', he'⟩, ⟨_, ⟨⟨t'₀, h'⟩, hb', rfl⟩⟩⟩ hsum'
  change e' + t'₀ = g at hsum'
  have hp₁ : (e, -h₁) ∈ ((E ×ˢ (Finset.univ : Finset H) : Finset (G × H)) : Set (G × H)) :=
    Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨heE, Finset.mem_univ _⟩)
  have hp₂ : (e', -h') ∈ ((E ×ˢ (Finset.univ : Finset H) : Finset (G × H)) : Set (G × H)) :=
    Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he', Finset.mem_univ _⟩)
  have huniq_zero := (AddSubgroup.isComplement_iff_existsUnique.mp hB (g, 0)).unique
    (y₁ := (⟨(e', -h'), hp₂⟩, ⟨(t'₀, h'), hb'⟩)) (y₂ := (⟨(e, -h₁), hp₁⟩, ⟨(t, h₁), hb⟩))
    (Prod.ext hsum' (neg_add_cancel h')) (Prod.ext hsum_fst (neg_add_cancel h₁))
  rcases Prod.ext_iff.mp huniq_zero with ⟨he_eq, hb_eq⟩
  exact Prod.ext
    (Subtype.ext (Prod.ext_iff.mp (congrArg Subtype.val he_eq)).1)
    (Subtype.ext (Prod.ext_iff.mp (congrArg Subtype.val hb_eq)).1)

/-- If $E \subseteq G$ is spectral and not a translational tile, then for any finite abelian group
$H$, the cylinder $E \times H \subseteq G \times H$ is likewise spectral and not a translational
tile. -/
theorem isSpectralSet_and_not_isTranslationalTile_prod_univ {G : Type*} [AddCommGroup G]
    {E : Finset G} (hspec : IsSpectralSet E) (hnot : ¬ IsTranslationalTile E)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    IsSpectralSet (E ×ˢ (Finset.univ : Finset H)) ∧
      ¬ IsTranslationalTile (E ×ˢ (Finset.univ : Finset H)) :=
  ⟨hspec.prod isSpectralSet_univ, fun htile ↦ hnot htile.of_prod_univ⟩

/-- Failure of `SpectralToTile` on $G$ propagates to $G \times H$ for every finite abelian group
$H$. -/
theorem not_spectralToTile_prod_of_left {G : Type*} [AddCommGroup G] (hnot : ¬ SpectralToTile G)
    (H : Type*) [AddCommGroup H] [Finite H] : ¬ SpectralToTile (G × H) := by
  let instFintypeH : Fintype H := Fintype.ofFinite H
  exact fun hprod ↦ hnot fun E hspec ↦
    (hprod (E ×ˢ Finset.univ) (hspec.prod isSpectralSet_univ)).of_prod_univ

end DirectProduct
end AddCommGroup

namespace AddEquiv
section FugledeTransfer

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `SpectralToTile` is invariant under additive group isomorphism. -/
theorem spectralToTile_iff (e : G ≃+ H) :
    AddCommGroup.SpectralToTile G ↔ AddCommGroup.SpectralToTile H :=
  ⟨fun hG _ hB ↦ by simpa [Finset.map_map] using (hG _ (hB.map_addEquiv e.symm)).map_addEquiv e,
   fun hH _ hA ↦ by simpa [Finset.map_map] using (hH _ (hA.map_addEquiv e)).map_addEquiv e.symm⟩

/-- `TileToSpectral` is invariant under additive group isomorphism. -/
theorem tileToSpectral_iff (e : G ≃+ H) :
    AddCommGroup.TileToSpectral G ↔ AddCommGroup.TileToSpectral H :=
  ⟨fun hG _ hB ↦ by simpa [Finset.map_map] using (hG _ (hB.map_addEquiv e.symm)).map_addEquiv e,
   fun hH _ hA ↦ by simpa [Finset.map_map] using (hH _ (hA.map_addEquiv e)).map_addEquiv e.symm⟩

/-- `FugledeConjectureOn` is invariant under additive group isomorphism. -/
theorem fugledeConjectureOn_iff (e : G ≃+ H) :
    AddCommGroup.FugledeConjectureOn G ↔ AddCommGroup.FugledeConjectureOn H := by
  rw [AddCommGroup.fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral,
    AddCommGroup.fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral,
    spectralToTile_iff e, tileToSpectral_iff e]

end FugledeTransfer
end AddEquiv

namespace ZMod

/-- On $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), `PaperLib.AddCommGroup.IsTranslationalTile A` is
equivalent to
the existence of $B \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfying `ZMod.IsTiling A B`. -/
theorem isTranslationalTile_iff_exists_isTiling {M : ℕ} [NeZero M] {A : Finset (ZMod M)} :
    AddCommGroup.IsTranslationalTile A ↔ ∃ B : Finset (ZMod M), ZMod.IsTiling A B :=
  AddCommGroup.isTranslationalTile_iff_exists_finset.trans <|
    exists_congr fun B ↦ (ZMod.isTiling_iff_isComplement A B).symm

/-- The **Cyclic Fuglede Conjecture**: for every positive modulus $N$ (`[NeZero N]`), a finite
subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is spectral if and only if $A$ is a translational tile
(`PaperLib.AddCommGroup.FugledeConjectureOn (ZMod N)`).

Posed on $\mathbb{R}^d$ in Bent Fuglede, *Commuting self-adjoint partial differential operators and
a group theoretic problem*, J. Functional Analysis **16** (1974), 101–121, and shown equivalent in
dimension $1$ (together with integer tiling rationality reductions) to the universal cyclic-group
conjecture in Dorin Ervin Dutkay and Chun-Kit Lai, *Some reductions of the spectral set conjecture
to integers*, Math. Proc. Cambridge Philos. Soc. **156** (2014), no. 1, 123–135. -/
@[expose] def CyclicFugledeConjecture : Prop :=
  ∀ (N : ℕ) [NeZero N], AddCommGroup.FugledeConjectureOn (ZMod N)

theorem cyclicFugledeConjecture_def :
    CyclicFugledeConjecture = ∀ (N : ℕ) [NeZero N], AddCommGroup.FugledeConjectureOn (ZMod N) := rfl

@[grind =]
theorem cyclicFugledeConjecture_iff :
    CyclicFugledeConjecture ↔ ∀ (N : ℕ) [NeZero N], AddCommGroup.FugledeConjectureOn (ZMod N) :=
  Iff.rfl

/-- Under `CyclicFugledeConjecture`, every nonzero cyclic group `ZMod N` satisfies
`PaperLib.AddCommGroup.SpectralToTile (ZMod N)`. -/
theorem CyclicFugledeConjecture.spectralToTile (h : CyclicFugledeConjecture) (N : ℕ) [NeZero N] :
    AddCommGroup.SpectralToTile (ZMod N) := (h N).spectralToTile

/-- Under `CyclicFugledeConjecture`, every nonzero cyclic group `ZMod N` satisfies
`PaperLib.AddCommGroup.TileToSpectral (ZMod N)`. -/
theorem CyclicFugledeConjecture.tileToSpectral (h : CyclicFugledeConjecture) (N : ℕ) [NeZero N] :
    AddCommGroup.TileToSpectral (ZMod N) := (h N).tileToSpectral

/-- Explicit `[Nontrivial]` positive benchmark on `ZMod 6`: the non-coset $3$-element subset
$\{0, 1, 2\} \subseteq \mathbb{Z}/6\mathbb{Z}$ is both a spectral set and a translational tile. -/
theorem isSpectralSet_and_isTranslationalTile_zmod_six :
    AddCommGroup.IsSpectralSet ({0, 1, 2} : Finset (ZMod 6)) ∧
      AddCommGroup.IsTranslationalTile ({0, 1, 2} : Finset (ZMod 6)) := by
  let A : Finset (ZMod 6) := {0, 1, 2}
  let H : AddSubgroup (ZMod 6) := (ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.ker
  have hH_coe : (H : Set (ZMod 6)) = (({0, 3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    ext x; simp only [H, SetLike.mem_coe, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.mem_ker,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have htiling : ZMod.IsTiling A ({0, 3} : Finset (ZMod 6)) := by
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hcomp : AddSubgroup.IsComplement (A : Set (ZMod 6)) (H : Set (ZMod 6)) :=
    hH_coe ▸ (ZMod.isTiling_iff_isComplement A {0, 3}).mp htiling
  exact ⟨AddCommGroup.isSpectralSet_of_isComplement_addSubgroup hcomp, ⟨H, hcomp⟩⟩

/-- Explicit `[Nontrivial]` negative benchmark on `ZMod 6`: although $|\{0, 2\}| = 2 \mid 6$, the
subset $\{0, 2\} \subseteq \mathbb{Z}/6\mathbb{Z}$ is neither spectral nor a translational tile. -/
theorem not_isSpectralSet_and_not_isTranslationalTile_zmod_six :
    ¬ AddCommGroup.IsSpectralSet ({0, 2} : Finset (ZMod 6)) ∧
      ¬ AddCommGroup.IsTranslationalTile ({0, 2} : Finset (ZMod 6)) := by
  let A : Finset (ZMod 6) := {0, 2}
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Λ, hΛ⟩
    have hcardΛ : Λ.card = 2 := hΛ.card_eq.symm.trans (by decide : A.card = 2)
    obtain ⟨χ, χ', hχ, hχ', hne⟩ := Finset.one_lt_card_iff.mp (by lia : 1 < Λ.card)
    have hsum := hΛ.sum_sub_eq_zero hχ hχ' hne
    rw [Finset.sum_pair (by decide : (0 : ZMod 6) ≠ 2), AddChar.map_zero_eq_one] at hsum
    have hval : (χ - χ') 2 = -1 := eq_neg_of_add_eq_zero_right hsum
    have hcube : ((χ - χ') 2) ^ 3 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show (3 : ℕ) • (2 : ZMod 6) = 0 by decide,
        AddChar.map_zero_eq_one]
    rw [hval] at hcube; norm_num at hcube
  · rcases isTranslationalTile_iff_exists_isTiling.mp h with ⟨B, htil⟩
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff] at htil; revert B htil; decide

end ZMod

end PaperLib
