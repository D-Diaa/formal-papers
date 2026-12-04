/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fontaine–Laffaille Filtered `φ`-Modules, Strictness, Duality, and Mazur's Inequality

Textbook theory of finite-length Fontaine–Laffaille filtered `φ`-modules over `p`-nilpotent rings
`R` (e.g. `ℤ / p^n ℤ`, char-`p` fields `k`) and strongly divisible `ℤ_[p]`-lattices under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): filtrations, divided Frobenius,
admissibility, strictness (Prop. 1.8 / Thm. 1.10), kernels/cokernels/SES additivity, twists `M(r)`,
duals `M^∨`, Mazur's Hodge–Newton inequality (`t_H ≤ t_N`), and `p = 5, 7` examples/counterexamples.

## References
* J.-M. Fontaine and G. Laffaille, *Construction de représentations p-adiques*, Ann. Sci. ENS **15**
  (1982), 547–608.
* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS **108** (2008), 1–181, §2.4.1.
* B. Mazur, *Frobenius and the Hodge filtration*, Bull. Amer. Math. Soc. **78** (1972), 653–667.
-/

public noncomputable section
open scoped BigOperators Polynomial
namespace PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
/-! ### 1. Decreasing Bounded Filtrations, Graded Pieces, and Strict Filtered Maps -/
section DecreasingFiltrationSection
/-- A `ℤ`-indexed **decreasing, exhaustive, separated filtration** `Fil^i M` by `R`-submodules. -/
structure DecreasingFiltration (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] where
  /-- The `i`-th filtration step `Fil^i M ≤ M`. -/
  fil : ℤ → Submodule R M
  /-- Decreasing monotonicity: `i ≤ j → Fil^j M ≤ Fil^i M`. -/
  antitone : Antitone fil
  /-- Exhaustivity: `Fil^a M = ⊤` for some `a : ℤ`. -/
  exhaustive : ∃ a : ℤ, fil a = ⊤
  /-- Separatedness: `Fil^b M = ⊥` for some `b : ℤ`. -/
  separated : ∃ b : ℤ, fil b = ⊥
variable {R : Type*} [CommRing R] {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
/-- Weight bounds `[a, b]`: `a ≤ b`, `Fil^a M = ⊤`, and `Fil^{b + 1} M = ⊥`. -/
@[expose] def DecreasingFiltration.HasWeightBounds (F : DecreasingFiltration R M) (a b : ℤ) :
    Prop := a ≤ b ∧ F.fil a = ⊤ ∧ F.fil (b + 1) = ⊥
/-- Fontaine–Laffaille weight range `[0, p - 2]`: `2 ≤ p`, `Fil^0 M = ⊤`, `Fil^{p - 1} M = ⊥`. -/
@[expose] def DecreasingFiltration.InFontaineLaffailleRange (F : DecreasingFiltration R M)
    (p : ℕ) : Prop := 2 ≤ p ∧ F.fil 0 = ⊤ ∧ F.fil ((p : ℤ) - 1) = ⊥
theorem DecreasingFiltration.mem_of_eq (F : DecreasingFiltration R M) {i j : ℤ} (h : i = j)
    {x : M} (hx : x ∈ F.fil i) : x ∈ F.fil j := h ▸ hx
theorem DecreasingFiltration.inFontaineLaffailleRange_iff_hasWeightBounds
    (F : DecreasingFiltration R M) {p : ℕ} (hp : 2 ≤ p) :
    F.InFontaineLaffailleRange p ↔ F.HasWeightBounds 0 ((p : ℤ) - 2) := by
  have heq : ((p : ℤ) - 2) + 1 = (p : ℤ) - 1 := by omega
  exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨by omega, h0, heq.symm ▸ h1⟩, fun ⟨_, h0, h1⟩ ↦ ⟨hp, h0, heq ▸ h1⟩⟩
theorem DecreasingFiltration.fil_eq_top_of_le (F : DecreasingFiltration R M) {a i : ℤ}
    (ha : F.fil a = ⊤) (hi : i ≤ a) : F.fil i = ⊤ := top_le_iff.mp (ha ▸ F.antitone hi)
theorem DecreasingFiltration.fil_eq_bot_of_ge (F : DecreasingFiltration R M) {b i : ℤ}
    (hb : F.fil b = ⊥) (hi : b ≤ i) : F.fil i = ⊥ := le_bot_iff.mp (hb ▸ F.antitone hi)
theorem DecreasingFiltration.exists_common_weightBounds_nat (F : DecreasingFiltration R M)
    (G : DecreasingFiltration R N) :
    ∃ (a : ℤ) (d : ℕ), F.HasWeightBounds a (a + d) ∧ G.HasWeightBounds a (a + d) := by
  obtain ⟨a₁, ha₁⟩ := F.exhaustive; obtain ⟨b₁, hb₁⟩ := F.separated
  obtain ⟨a₂, ha₂⟩ := G.exhaustive; obtain ⟨b₂, hb₂⟩ := G.separated
  let a := min (min a₁ a₂) (min (b₁ - 1) (b₂ - 1))
  let b := max (max a₁ a₂) (max (b₁ - 1) (b₂ - 1))
  refine ⟨a, (b - a).toNat, ?_, ?_⟩ <;> rw [show a + ((b - a).toNat : ℤ) = b by omega]
  · exact ⟨by omega, F.fil_eq_top_of_le ha₁ (by omega), F.fil_eq_bot_of_ge hb₁ (by omega)⟩
  · exact ⟨by omega, G.fil_eq_top_of_le ha₂ (by omega), G.fil_eq_bot_of_ge hb₂ (by omega)⟩
theorem DecreasingFiltration.exists_weightBounds_nat (F : DecreasingFiltration R M) :
    ∃ (a : ℤ) (d : ℕ), F.HasWeightBounds a (a + d) :=
  let ⟨a, d, h, _⟩ := F.exists_common_weightBounds_nat F; ⟨a, d, h⟩
/-- Graded quotient `gr^i M = Fil^i M / Fil^{i + 1} M`. -/
abbrev DecreasingFiltration.gr (F : DecreasingFiltration R M) (i : ℤ) : Type _ :=
  F.fil i ⧸ ((F.fil (i + 1)).comap (F.fil i).subtype)
/-- Canonical transport isomorphism `gr^i M →ₗ[R] gr^j M` along `i = j`. -/
@[expose] def DecreasingFiltration.grCast (F : DecreasingFiltration R M) {i j : ℤ} (h : i = j) :
    F.gr i →ₗ[R] F.gr j := by subst h; exact LinearMap.id
@[simp] theorem DecreasingFiltration.grCast_mkQ (F : DecreasingFiltration R M) {i j : ℤ}
    (h : i = j) (x : F.fil i) :
    F.grCast h (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, h ▸ x.2⟩ := by subst h; rfl
private theorem range_stepIncl (F : DecreasingFiltration R M) (i : ℤ) :
    LinearMap.range (Submodule.inclusion (F.antitone (by omega : i ≤ i + 1))) =
      (F.fil (i + 1)).comap (F.fil i).subtype := by
  ext ⟨x, _⟩
  simp only [LinearMap.mem_range, Submodule.inclusion_apply, Submodule.mem_comap,
    Submodule.coe_subtype, Subtype.mk.injEq]
  exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
private theorem telescope_Icc {α : Type*} [AddCommMonoid α] (f g : ℤ → α) {a b : ℤ} (hab : a ≤ b)
    (hstep : ∀ i : ℤ, f i = f (i + 1) + g i) : f a = f (b + 1) + ∑ i ∈ Finset.Icc a b, g i := by
  have haux : ∀ d : ℕ, f a = f (a + d) + ∑ i ∈ Finset.Ico a (a + d), g i := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show Finset.Ico a (a + ↑(d + 1)) = insert (a + d) (Finset.Ico a (a + d)) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        show a + ((d + 1 : ℕ) : ℤ) = (a + d) + 1 by omega, ih, hstep (a + d)]; ac_rfl
  simpa only [show a + ((b + 1 - a).toNat : ℤ) = b + 1 by omega, show Finset.Ico a (b + 1) =
    Finset.Icc a b by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] using
      haux (b + 1 - a).toNat
theorem DecreasingFiltration.length_fil_eq_add_gr (F : DecreasingFiltration R M) (i : ℤ) :
    Module.length R (F.fil i) = Module.length R (F.fil (i + 1)) + Module.length R (F.gr i) :=
  Module.length_eq_add_of_exact (Submodule.inclusion (F.antitone (by omega : i ≤ i + 1))) _
    (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
    (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, range_stepIncl])
theorem DecreasingFiltration.sum_length_gr_eq (F : DecreasingFiltration R M) {a b : ℤ}
    (hb : F.HasWeightBounds a b) :
    ∑ i ∈ Finset.Icc a b, Module.length R (F.gr i) = Module.length R M := by
  have h := telescope_Icc (fun i ↦ Module.length R (F.fil i)) (fun i ↦ Module.length R (F.gr i))
    hb.1 F.length_fil_eq_add_gr
  rw [hb.2.1, hb.2.2, Module.length_top, Module.length_bot, zero_add] at h; exact h.symm
section FieldHodgeTate
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
/-- The `i`-th **Hodge–Tate multiplicity** `h_i(V) = dim_k (gr^i V)`. -/
@[expose] def DecreasingFiltration.hodgeMult (F : DecreasingFiltration k V) (i : ℤ) : ℕ :=
  Module.finrank k (F.gr i)
/-- The **Hodge number** `t_H(V) = ∑_{i ∈ [a, b]} i · h_i(V)`. -/
@[expose] def DecreasingFiltration.hodgeNumber (F : DecreasingFiltration k V) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc a b, i * (F.hodgeMult i : ℤ)
/-- Regularity (distinct Hodge–Tate weights): `∀ i, h_i(V) ≤ 1`. -/
@[expose] def DecreasingFiltration.IsRegular (F : DecreasingFiltration k V) : Prop :=
  ∀ i : ℤ, F.hodgeMult i ≤ 1
theorem DecreasingFiltration.finrank_fil_eq_add_hodgeMult [FiniteDimensional k V]
    (F : DecreasingFiltration k V) (i : ℤ) :
    Module.finrank k (F.fil i) = Module.finrank k (F.fil (i + 1)) + F.hodgeMult i := by
  have h1 := Submodule.finrank_quotient_add_finrank ((F.fil (i + 1)).comap (F.fil i).subtype)
  have h2 : Module.finrank k ((F.fil (i + 1)).comap (F.fil i).subtype) =
      Module.finrank k (F.fil (i + 1)) := by
    rw [← range_stepIncl F i]
    exact (LinearEquiv.ofInjective _ (Submodule.inclusion_injective _)).symm.finrank_eq
  rw [h2] at h1; dsimp only [DecreasingFiltration.hodgeMult, DecreasingFiltration.gr]; omega
theorem DecreasingFiltration.sum_hodgeMult_eq_finrank [FiniteDimensional k V]
    (F : DecreasingFiltration k V) {a b : ℤ} (hb : F.HasWeightBounds a b) :
    ∑ i ∈ Finset.Icc a b, F.hodgeMult i = Module.finrank k V := by
  have h := telescope_Icc (fun i ↦ Module.finrank k (F.fil i)) F.hodgeMult hb.1
    F.finrank_fil_eq_add_hodgeMult
  rw [hb.2.1, hb.2.2, finrank_top, finrank_bot, zero_add] at h; exact h.symm
theorem DecreasingFiltration.finrank_le_sub_one_of_regular [FiniteDimensional k V]
    (F : DecreasingFiltration k V) {p : ℕ} (hr : F.InFontaineLaffailleRange p)
    (hreg : F.IsRegular) : Module.finrank k V ≤ p - 1 := by
  rw [← F.sum_hodgeMult_eq_finrank ((F.inFontaineLaffailleRange_iff_hasWeightBounds hr.1).mp hr)]
  exact (Finset.sum_le_sum fun i _ ↦ hreg i).trans (by simp [Int.card_Icc]; have := hr.1; omega)
end FieldHodgeTate
/-- Filtered linear map: `f(Fil^i M) ≤ Fil^i N` for all `i`. -/
@[expose] def IsFilteredMap (F : DecreasingFiltration R M) (G : DecreasingFiltration R N)
    (f : M →ₗ[R] N) : Prop := ∀ i : ℤ, Submodule.map f (F.fil i) ≤ G.fil i
/-- Strict filtered linear map: `f(Fil^i M) = im(f) ⊓ Fil^i N` for all `i`. -/
@[expose] def IsStrictFilteredMap (F : DecreasingFiltration R M) (G : DecreasingFiltration R N)
    (f : M →ₗ[R] N) : Prop := ∀ i : ℤ, Submodule.map f (F.fil i) = LinearMap.range f ⊓ G.fil i
theorem IsStrictFilteredMap.isFilteredMap {F : DecreasingFiltration R M}
    {G : DecreasingFiltration R N} {f : M →ₗ[R] N} (hs : IsStrictFilteredMap F G f) :
    IsFilteredMap F G f := fun i ↦ (hs i).le.trans inf_le_right
/-- Restriction of a filtered map `f` to `Fil^i M →ₗ[R] Fil^i N`. -/
@[expose] def filteredRestrict {F : DecreasingFiltration R M} {G : DecreasingFiltration R N}
    (f : M →ₗ[R] N) (hf : IsFilteredMap F G f) (i : ℤ) : F.fil i →ₗ[R] G.fil i :=
  LinearMap.restrict f (p := F.fil i) (q := G.fil i) fun x hx ↦ hf i ⟨x, hx, rfl⟩
/-- Induced graded map `gr^i f : gr^i M →ₗ[R] gr^i N`. -/
@[expose] def grMap {F : DecreasingFiltration R M} {G : DecreasingFiltration R N}
    (f : M →ₗ[R] N) (hf : IsFilteredMap F G f) (i : ℤ) : F.gr i →ₗ[R] G.gr i :=
  Submodule.mapQ ((F.fil (i + 1)).comap (F.fil i).subtype)
    ((G.fil (i + 1)).comap (G.fil i).subtype) (filteredRestrict f hf i) fun x hx ↦
      hf (i + 1) ⟨x.1, hx, rfl⟩
section StrictSES
variable {F : DecreasingFiltration R M} {G : DecreasingFiltration R N}
  {H : DecreasingFiltration R P} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
  (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g)
  (hex : LinearMap.range f = LinearMap.ker g)
  (hf_st : IsStrictFilteredMap F G f) (hg_st : IsStrictFilteredMap G H g)
include hf_inj hg_surj hex in
/-- **Exactness of `gr^i` along a strict short exact sequence**. -/
theorem exact_grMap_of_strict_ses (i : ℤ) :
    Function.Injective (grMap f hf_st.isFilteredMap i) ∧
      Function.Surjective (grMap g hg_st.isFilteredMap i) ∧
      Function.Exact (grMap f hf_st.isFilteredMap i) (grMap g hg_st.isFilteredMap i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x', hx', hfx'⟩ := (hf_st (i + 1)).ge
      ⟨⟨x, rfl⟩, (Submodule.Quotient.mk_eq_zero ((G.fil (i + 1)).comap (G.fil i).subtype)).mp hq⟩
    rw [Submodule.Quotient.mk_eq_zero]; exact (hf_inj hfx') ▸ hx'
  · intro q; obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, hgy⟩ := (hg_st i).ge ⟨by rw [LinearMap.range_eq_top.mpr hg_surj]; trivial, hz⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, congrArg Submodule.Quotient.mk (Subtype.ext hgy)⟩
  · rw [LinearMap.exact_iff]; ext q; obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun hker ↦ ?_, fun ⟨q', hq'⟩ ↦ ?_⟩
    · obtain ⟨y', hy', hgy'⟩ := (hg_st (i + 1)).ge ⟨⟨y, rfl⟩,
        (Submodule.Quotient.mk_eq_zero ((H.fil (i + 1)).comap (H.fil i).subtype)).mp hker⟩
      obtain ⟨x, hx, hfx⟩ := (hf_st i).ge
        ⟨hex.symm ▸ (by simp [LinearMap.mem_ker, map_sub, hgy']),
         Submodule.sub_mem _ hy (G.antitone (by omega) hy')⟩
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      change Submodule.Quotient.mk (filteredRestrict f _ i ⟨x, hx⟩) = _
      rw [Submodule.Quotient.eq]; change f x - y ∈ G.fil (i + 1)
      rw [show f x - y = -y' by rw [hfx]; abel]; exact Submodule.neg_mem _ hy'
    · obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [LinearMap.mem_ker, ← hq']; change Submodule.Quotient.mk (filteredRestrict g _ i _) = 0
      rw [Submodule.Quotient.mk_eq_zero]; change g (f x) ∈ H.fil (i + 1)
      have hgf : g (f x) = 0 := by have hm : f x ∈ LinearMap.ker g := hex ▸ ⟨x, rfl⟩; exact hm
      rw [hgf]; exact Submodule.zero_mem _
include hf_inj hg_surj hex hf_st hg_st in
theorem length_gr_add_of_strict_ses (i : ℤ) :
    Module.length R (G.gr i) = Module.length R (F.gr i) + Module.length R (H.gr i) :=
  let ⟨h1, h2, h3⟩ := exact_grMap_of_strict_ses hf_inj hg_surj hex hf_st hg_st i
  Module.length_eq_add_of_exact _ _ h1 h2 h3
end StrictSES
theorem hodgeMult_add_of_strict_ses {k : Type*} [Field k] {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [FiniteDimensional k V₂] [AddCommGroup V₃] [Module k V₃]
    {F : DecreasingFiltration k V₁} {G : DecreasingFiltration k V₂}
    {H : DecreasingFiltration k V₃} {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃}
    (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (hf_st : IsStrictFilteredMap F G f) (hg_st : IsStrictFilteredMap G H g) (i : ℤ) :
    G.hodgeMult i = F.hodgeMult i + H.hodgeMult i := by
  obtain ⟨hinj, hsurj, hex_gr⟩ := exact_grMap_of_strict_ses hf_inj hg_surj hex hf_st hg_st i
  have hrk := LinearMap.finrank_range_add_finrank_ker (grMap g hg_st.isFilteredMap i)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, LinearMap.exact_iff.mp hex_gr,
    LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm] at hrk
  dsimp only [DecreasingFiltration.hodgeMult]; omega
end DecreasingFiltrationSection
/-! ### 2. Filtered `φ`-Modules, Divided-Frobenius Presentation `Q(M)`, and Admissibility -/
section FilteredPhiModSection
/-- A **Fontaine–Laffaille filtered `φ`-module** over `R` at prime `p`. -/
structure FilteredPhiMod (R : Type*) [CommRing R] (p : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] extends DecreasingFiltration R M where
  /-- The `i`-th divided Frobenius map `φ_i : Fil^i M →ₗ[R] M`. -/
  phi : ∀ i : ℤ, fil i →ₗ[R] M
  /-- Divided Frobenius compatibility `φ_i|_{Fil^{i+1}} = p • φ_{i+1}`. -/
  phi_compat : ∀ (i : ℤ) (x : fil (i + 1)),
    phi i ⟨x.1, antitone (by omega : i ≤ i + 1) x.2⟩ = (p : R) • phi (i + 1) x
  /-- Strong divisibility / admissibility: `⨆_i im(φ_i) = ⊤`. -/
  admissible : ⨆ i : ℤ, LinearMap.range (phi i) = ⊤
variable {R : Type*} [CommRing R] {p : ℕ} {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
theorem FilteredPhiMod.phi_congr (M : FilteredPhiMod R p A) {i j : ℤ} (h : i = j)
    (x : M.fil i) : M.phi i x = M.phi j ⟨x.1, h ▸ x.2⟩ := by subst h; rfl
theorem FilteredPhiMod.eq_of_comp_phi (M : FilteredPhiMod R p A) {f g : A →ₗ[R] B}
    (h : ∀ (i : ℤ) (x : M.fil i), f (M.phi i x) = g (M.phi i x)) : f = g := by
  have hle : (⨆ i : ℤ, LinearMap.range (M.phi i)) ≤ LinearMap.eqLocus f g :=
    iSup_le fun i _ ⟨x, hx⟩ ↦ hx ▸ h i x
  rw [M.admissible] at hle; exact LinearMap.ext fun _ ↦ hle Submodule.mem_top
/-- A **morphism of filtered `φ`-modules**: an `R`-linear map preserving `Fil^i` and `φ_i`. -/
structure FilteredPhiHom (M₁ : FilteredPhiMod R p A) (M₂ : FilteredPhiMod R p B) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : A →ₗ[R] B
  /-- Preservation of the filtration: `f(Fil^i M₁) ≤ Fil^i M₂`. -/
  map_fil : ∀ i : ℤ, Submodule.map toLinearMap (M₁.fil i) ≤ M₂.fil i
  /-- Compatibility with divided Frobenius maps `φ_i`. -/
  map_phi : ∀ (i : ℤ) (x : M₁.fil i),
    toLinearMap (M₁.phi i x) = M₂.phi i ⟨toLinearMap x.1, map_fil i ⟨x.1, x.2, rfl⟩⟩
instance instCoeFunFilteredPhiHom {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B} :
    CoeFun (FilteredPhiHom M₁ M₂) (fun _ ↦ A → B) where coe f := f.toLinearMap
@[ext] theorem FilteredPhiHom.ext {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    {f g : FilteredPhiHom M₁ M₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact LinearMap.ext h
/-- Identity morphism of filtered `φ`-modules. -/
@[expose] def FilteredPhiHom.id (M : FilteredPhiMod R p A) : FilteredPhiHom M M :=
  ⟨LinearMap.id, fun _ ↦ by simp, fun _ _ ↦ rfl⟩
/-- Composition of morphisms of filtered `φ`-modules. -/
@[expose] def FilteredPhiHom.comp {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    {M₃ : FilteredPhiMod R p C} (g : FilteredPhiHom M₂ M₃) (f : FilteredPhiHom M₁ M₂) :
    FilteredPhiHom M₁ M₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap,
    fun i ↦ by
      rw [Submodule.map_comp]; exact (Submodule.map_mono (f.map_fil i)).trans (g.map_fil i),
    fun i x ↦ by
      change g.toLinearMap (f.toLinearMap (M₁.phi i x)) = _; rw [f.map_phi i x, g.map_phi i]; rfl⟩
/-- The `R`-submodule of `A →ₗ[R] B` consisting of filtered `φ`-module morphisms. -/
@[expose] def FilteredPhiHom.submodule (M₁ : FilteredPhiMod R p A) (M₂ : FilteredPhiMod R p B) :
    Submodule R (A →ₗ[R] B) where
  carrier := { f | ∃ h : IsFilteredMap M₁.toDecreasingFiltration M₂.toDecreasingFiltration f,
    ∀ (i : ℤ) (x : M₁.fil i), f (M₁.phi i x) = M₂.phi i ⟨f x.1, h i ⟨x.1, x.2, rfl⟩⟩ }
  zero_mem' := ⟨fun _ ↦ by simp, fun i _ ↦ (map_zero (M₂.phi i)).symm⟩
  add_mem' := fun {f g} ⟨hf, hpf⟩ ⟨hg, hpg⟩ ↦
    ⟨fun i _ ⟨x, hx, h⟩ ↦ h ▸ add_mem (hf i ⟨x, hx, rfl⟩) (hg i ⟨x, hx, rfl⟩),
      fun i x ↦ by
        change f (M₁.phi i x) + g (M₁.phi i x) = _; rw [hpf i x, hpg i x, ← map_add]; rfl⟩
  smul_mem' := fun r {f} ⟨hf, hpf⟩ ↦
    ⟨fun i _ ⟨x, hx, h⟩ ↦ h ▸ Submodule.smul_mem _ r (hf i ⟨x, hx, rfl⟩),
      fun i x ↦ by change r • f (M₁.phi i x) = _; rw [hpf i x, ← map_smul]; rfl⟩
/-- Direct sum `⨁_{k=0}^d Fil^{a + k} M`. -/
abbrev FilSum (F : DecreasingFiltration R A) (a : ℤ) (d : ℕ) : Type _ :=
  ∀ k : Fin (d + 1), F.fil (a + k.1)
/-- Domain `⨁_{k=0}^{d-1} Fil^{a + k + 1} M` of the relation map `ι_p`. -/
abbrev FilRelDom (F : DecreasingFiltration R A) (a : ℤ) (d : ℕ) : Type _ :=
  ∀ k : Fin d, F.fil (a + k.1 + 1)
/-- Zero-shift inclusion `FilRelDom F a d →ₗ[R] FilSum F a d`, `(y_0, ..., y_{d-1}, 0)`. -/
@[expose] def filShiftZero (F : DecreasingFiltration R A) (a : ℤ) (d : ℕ) :
    FilRelDom F a d →ₗ[R] FilSum F a d where
  toFun y k := if h : k.1 < d then
    ⟨(y ⟨k.1, h⟩).1, F.antitone (by omega : a + k.1 ≤ a + k.1 + 1) (y ⟨k.1, h⟩).2⟩ else 0
  map_add' _ _ := by funext k; ext; by_cases h : k.1 < d <;> simp [h]
  map_smul' _ _ := by funext k; ext; by_cases h : k.1 < d <;> simp [h]
/-- One-shift inclusion `FilRelDom F a d →ₗ[R] FilSum F a d`, `(0, y_0, ..., y_{d-1})`. -/
@[expose] def filShiftOne (F : DecreasingFiltration R A) (a : ℤ) (d : ℕ) :
    FilRelDom F a d →ₗ[R] FilSum F a d where
  toFun y k := if h : 0 < k.1 then ⟨(y ⟨k.1 - 1, by omega⟩).1,
    F.mem_of_eq (show a + ((k.1 - 1 : ℕ) : ℤ) + 1 = a + k.1 by omega)
      (y ⟨k.1 - 1, by omega⟩).2⟩ else 0
  map_add' _ _ := by
    funext k; ext; by_cases h : 0 < k.1 <;>
      simp only [h, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, ZeroMemClass.coe_zero, add_zero]
  map_smul' _ _ := by
    funext k; ext; by_cases h : 0 < k.1 <;> simp only [h, ↓reduceDIte, Pi.smul_apply,
      SetLike.val_smul, ZeroMemClass.coe_zero, smul_zero, RingHom.id_apply]
/-- Canonical divided-Frobenius relation map `ι_p = filShiftZero - p • filShiftOne`. -/
@[expose] def filRelMap (F : DecreasingFiltration R A) (p : ℕ) (a : ℤ) (d : ℕ) :
    FilRelDom F a d →ₗ[R] FilSum F a d := filShiftZero F a d - (p : R) • filShiftOne F a d
theorem filRelMap_apply_val (F : DecreasingFiltration R A) (p : ℕ) (a : ℤ) (d : ℕ)
    (y : FilRelDom F a d) (k : Fin (d + 1)) :
    (filRelMap F p a d y k).1 =
      (if h : k.1 < d then (y ⟨k.1, h⟩).1 else 0) -
        (if h : 0 < k.1 then (p : R) • (y ⟨k.1 - 1, by omega⟩).1 else 0) := by
  change (filShiftZero F a d y k).1 - (p : R) • (filShiftOne F a d y k).1 = _
  by_cases h1 : k.1 < d <;> by_cases h2 : 0 < k.1 <;>
    simp only [filShiftZero, filShiftOne, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, ↓reduceDIte,
      ZeroMemClass.coe_zero, smul_zero]
private theorem filRelMap_zero_below (F : DecreasingFiltration R A) (p : ℕ) (a : ℤ) (d : ℕ)
    (y : FilRelDom F a d) (m : ℕ) (hm : m ≤ d)
    (h0 : ∀ r : ℕ, (hr : r < m) → (filRelMap F p a d y ⟨r, by omega⟩).1 = 0) :
    ∀ r : ℕ, (hr : r < m) → y ⟨r, by omega⟩ = 0 := fun r ↦ by
  induction r with
  | zero =>
    intro hr; have h := h0 0 hr; rw [filRelMap_apply_val] at h
    simp only [show (0 : ℕ) < d by omega, ↓reduceDIte, lt_self_iff_false, sub_zero] at h
    exact Subtype.ext h
  | succ r ihr =>
    intro hr; have hprev := ihr (by omega); have h := h0 (r + 1) hr; rw [filRelMap_apply_val] at h
    simp only [show r + 1 < d by omega, ↓reduceDIte, Nat.succ_pos'] at h
    have hsub : (y ⟨(r + 1) - 1, by omega⟩).1 = (y ⟨r, by omega⟩).1 :=
      congrArg (fun i : Fin d ↦ (y i).1) (Fin.ext (Nat.add_sub_cancel r 1))
    rw [hsub, hprev, ZeroMemClass.coe_zero, smul_zero, sub_zero] at h; exact Subtype.ext h
theorem filRelMap_injective (F : DecreasingFiltration R A) (p : ℕ) (a : ℤ) (d : ℕ) :
    Function.Injective (filRelMap F p a d) := by
  rw [injective_iff_map_eq_zero]; intro y hy; funext ⟨r, hr⟩
  exact filRelMap_zero_below F p a d y d le_rfl
    (fun k hk ↦ congrArg (fun s : FilSum F a d ↦ (s ⟨k, by omega⟩).1) hy) r hr
/-- Canonical **divided-Frobenius quotient** `Q(F; p, a, d) = FilSum / im(ι_p)`. -/
abbrev DivFrobQuot (F : DecreasingFiltration R A) (p : ℕ) (a : ℤ) (d : ℕ) : Type _ :=
  FilSum F a d ⧸ LinearMap.range (filRelMap F p a d)
/-- Splitting `FilSum F a d ≃ₗ[R] F.fil a × FilRelDom F a d`. -/
@[expose] def filSumEquivProd (F : DecreasingFiltration R A) (a : ℤ) (d : ℕ) :
    FilSum F a d ≃ₗ[R] F.fil a × FilRelDom F a d where
  toFun s :=
    (⟨(s ⟨0, Nat.zero_lt_succ d⟩).1, F.mem_of_eq (by simp) (s ⟨0, Nat.zero_lt_succ d⟩).2⟩,
      fun k ↦ ⟨(s k.succ).1, F.mem_of_eq (by simp; omega) (s k.succ).2⟩)
  invFun q k := if h : k.1 = 0 then ⟨q.1.1, F.mem_of_eq (by omega) q.1.2⟩
    else ⟨(q.2 ⟨k.1 - 1, by omega⟩).1,
      F.mem_of_eq (show a + ((k.1 - 1 : ℕ) : ℤ) + 1 = a + k.1 by omega)
        (q.2 ⟨k.1 - 1, by omega⟩).2⟩
  left_inv s := by funext ⟨k, hk⟩; cases k with | zero => ext; simp | succ k => ext; simp
  right_inv q := by ext <;> simp
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
private theorem inj_of_surj_eq_length [IsNoetherian R B] [IsArtinian R B]
    (g : A →ₗ[R] B) (hsurj : Function.Surjective g) (hlen : Module.length R A = Module.length R B) :
    Function.Injective g := by
  have hex := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) hsurj (LinearMap.exact_subtype_ker_map g)
  rw [hlen] at hex
  have : Subsingleton (LinearMap.ker g) := Module.length_eq_zero_iff.mp
    (WithTop.add_right_cancel Module.length_ne_top (hex.symm.trans (zero_add _).symm))
  exact (injective_iff_map_eq_zero g).mpr fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker g) 0)
private theorem surj_of_inj_eq_length [IsNoetherian R B] [IsArtinian R B]
    (g : A →ₗ[R] B) (hinj : Function.Injective g) (hlen : Module.length R A = Module.length R B) :
    Function.Surjective g := by
  have hex := Module.length_eq_add_of_exact (LinearMap.range g).subtype (LinearMap.range g).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [(LinearEquiv.ofInjective g hinj).symm.length_eq, hlen, add_comm] at hex
  have : Subsingleton (B ⧸ LinearMap.range g) := Module.length_eq_zero_iff.mp
    (WithTop.add_right_cancel Module.length_ne_top (hex.symm.trans (zero_add _).symm))
  exact fun y ↦ (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim _ _ : Submodule.Quotient.mk (p := LinearMap.range g) y = 0)
theorem length_divFrobQuot_eq [IsNoetherian R A] [IsArtinian R A]
    (F : DecreasingFiltration R A) (p : ℕ) {a : ℤ} {d : ℕ} (ha : F.fil a = ⊤) :
    Module.length R (DivFrobQuot F p a d) = Module.length R A := by
  have hfin : Module.length R (FilRelDom F a d) ≠ ⊤ := by
    rw [Module.length_pi_of_fintype]
    exact ne_of_lt (WithTop.sum_lt_top.mpr fun k _ ↦
      (Module.length_le_of_injective (F.fil (a + k.1 + 1)).subtype
        (Submodule.subtype_injective _)).trans_lt Module.length_ne_top.lt_top)
  have h1 := Module.length_eq_add_of_exact (LinearMap.range (filRelMap F p a d)).subtype
    (LinearMap.range (filRelMap F p a d)).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [(LinearEquiv.ofInjective _ (filRelMap_injective F p a d)).symm.length_eq] at h1
  have h2 : Module.length R (FilSum F a d) = Module.length R A + Module.length R (FilRelDom F a d)
    := by rw [(filSumEquivProd F a d).length_eq, Module.length_prod, ha, Module.length_top]
  have hsum : Module.length R (DivFrobQuot F p a d) + Module.length R (FilRelDom F a d) =
      Module.length R A + Module.length R (FilRelDom F a d) := by rw [add_comm, ← h1, h2]
  exact WithTop.add_right_cancel hfin hsum
/-- Unquotiented divided-Frobenius sum map `Φ_sum : FilSum →ₗ[R] A`. -/
@[expose] def FilteredPhiMod.divFrobSum (M : FilteredPhiMod R p A) (a : ℤ) (d : ℕ) :
    FilSum M.toDecreasingFiltration a d →ₗ[R] A where
  toFun s := ∑ k : Fin (d + 1), M.phi (a + k.1) (s k)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
theorem FilteredPhiMod.divFrobSum_comp_filRelMap (M : FilteredPhiMod R p A) (a : ℤ) (d : ℕ) :
    (M.divFrobSum a d).comp (filRelMap M.toDecreasingFiltration p a d) = 0 := by
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, filRelMap, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul, sub_eq_zero]
  change ∑ k : Fin (d + 1), M.phi (a + k.1) (filShiftZero M.toDecreasingFiltration a d y k) =
    (p : R) • ∑ k : Fin (d + 1), M.phi (a + k.1) (filShiftOne M.toDecreasingFiltration a d y k)
  rw [Finset.smul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : filShiftZero M.toDecreasingFiltration a d y (Fin.last d) = 0 := by
    ext; simp [filShiftZero]
  have hzero : filShiftOne M.toDecreasingFiltration a d y 0 = 0 := by ext; simp [filShiftOne]
  rw [hlast, hzero, map_zero, map_zero, add_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [filShiftZero, filShiftOne, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc,
    Fin.val_succ, Nat.succ_pos', Fin.is_lt, ↓reduceDIte]
  rw [M.phi_compat (a + j.1) (y j)]
  congr 1; rw [M.phi_congr (show a + ((j.1 + 1 : ℕ) : ℤ) = a + j.1 + 1 by omega)]; congr 1
/-- Canonical descended divided-Frobenius map `Φ_M : DivFrobQuot M p a d →ₗ[R] A`. -/
@[expose] def FilteredPhiMod.divFrobMap (M : FilteredPhiMod R p A) (a : ℤ) (d : ℕ) :
    DivFrobQuot M.toDecreasingFiltration p a d →ₗ[R] A :=
  Submodule.liftQ (LinearMap.range (filRelMap M.toDecreasingFiltration p a d))
    (M.divFrobSum a d) fun _ ⟨y, hy⟩ ↦ hy ▸ LinearMap.congr_fun (M.divFrobSum_comp_filRelMap a d) y
@[simp] theorem FilteredPhiMod.divFrobMap_mkQ (M : FilteredPhiMod R p A) (a : ℤ) (d : ℕ)
    (s : FilSum M.toDecreasingFiltration a d) :
    M.divFrobMap a d (Submodule.Quotient.mk s) = ∑ k : Fin (d + 1), M.phi (a + k.1) (s k) := rfl
theorem FilteredPhiMod.divFrobMap_surjective (M : FilteredPhiMod R p A) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) : Function.Surjective (M.divFrobMap a d) := by
  rw [← LinearMap.range_eq_top]
  refine top_le_iff.mp (M.admissible ▸ iSup_le fun i _ ⟨x, hx⟩ ↦ hx ▸ ?_)
  have hmem : ∀ (j : ℤ) (z : M.fil j), M.phi j z ∈ LinearMap.range (M.divFrobSum a d) := by
    intro j z
    by_cases hlt : j < a
    · have haux : ∀ n : ℕ, ∀ (z : M.fil (a - n)),
          M.phi (a - n) z ∈ LinearMap.range (M.divFrobSum a d) := fun n ↦ by
        induction n with
        | zero =>
          intro z; refine ⟨fun k ↦ if h : k.1 = 0 then ⟨z.1, M.mem_of_eq (by omega) z.2⟩ else 0, ?_⟩
          change ∑ k : Fin (d + 1), M.phi (a + k.1) _ = M.phi (a - 0) z
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ,
            Nat.succ_ne_zero, map_zero, Finset.sum_const_zero, add_zero]
          exact M.phi_congr (by omega) _
        | succ n ih =>
          intro z; have hstep : a - ((n + 1 : ℕ) : ℤ) + 1 = a - n := by omega
          have hc := M.phi_compat (a - ((n + 1 : ℕ) : ℤ))
            ⟨z.1, by rw [hstep, M.fil_eq_top_of_le hb.2.1 (by omega)]; trivial⟩
          rw [M.phi_congr hstep] at hc; exact hc ▸ Submodule.smul_mem _ _ (ih _)
      rw [M.phi_congr (show j = a - ((a - j).toNat : ℤ) by omega)]; exact haux (a - j).toNat _
    · by_cases hgt : a + d < j
      · have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot R).mp
          ((M.fil_eq_bot_of_ge hb.2.2 (by omega : a + d + 1 ≤ j)) ▸ z.2))
        rw [hz0, map_zero]; exact Submodule.zero_mem _
      · let idx : Fin (d + 1) := ⟨(j - a).toNat, by omega⟩
        have hidx : a + (idx.1 : ℤ) = j := by simp only [idx]; omega
        refine ⟨fun k ↦ if h : k = idx then
            ⟨z.1, M.mem_of_eq (show j = a + k.1 by rw [h, hidx]) z.2⟩ else 0, ?_⟩
        change ∑ k : Fin (d + 1), M.phi (a + k.1) _ = M.phi j z
        rw [Finset.sum_eq_single idx (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp only [↓reduceDIte]; exact M.phi_congr hidx _
  obtain ⟨s, hs⟩ := hmem i x; exact ⟨Submodule.Quotient.mk s, hs⟩
theorem FilteredPhiMod.divFrobMap_bijective [IsNoetherian R A] [IsArtinian R A]
    (M : FilteredPhiMod R p A) {a : ℤ} {d : ℕ} (hb : M.HasWeightBounds a (a + d)) :
    Function.Bijective (M.divFrobMap a d) :=
  ⟨inj_of_surj_eq_length _ (M.divFrobMap_surjective hb)
    (length_divFrobQuot_eq M.toDecreasingFiltration p hb.2.1), M.divFrobMap_surjective hb⟩
/-- Canonical divided-Frobenius isomorphism `DivFrobQuot M p a d ≃ₗ[R] A`. -/
@[expose] def FilteredPhiMod.divFrobEquiv [IsNoetherian R A] [IsArtinian R A]
    (M : FilteredPhiMod R p A) {a : ℤ} {d : ℕ} (hb : M.HasWeightBounds a (a + d)) :
    DivFrobQuot M.toDecreasingFiltration p a d ≃ₗ[R] A :=
  LinearEquiv.ofBijective (M.divFrobMap a d) (M.divFrobMap_bijective hb)
section CharPGradedEquiv
variable {k : Type*} [Field k] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V]
/-- Over a char-`p` field `k`, `φ_i` descends to `grPhi i : gr^i V →ₗ[k] V`. -/
@[expose] def FilteredPhiMod.grPhi (M : FilteredPhiMod k p V) (i : ℤ) : M.gr i →ₗ[k] V :=
  Submodule.liftQ ((M.fil (i + 1)).comap (M.fil i).subtype) (M.phi i) fun x hx ↦ by
    have h := M.phi_compat i ⟨x.1, hx⟩; rw [CharP.cast_eq_zero k p, zero_smul] at h; exact h
@[simp] theorem FilteredPhiMod.grPhi_mkQ (M : FilteredPhiMod k p V) (i : ℤ) (x : M.fil i) :
    M.grPhi i (Submodule.Quotient.mk x) = M.phi i x := rfl
/-- Graded Frobenius sum map `(∀ j, gr^{a+j} V) →ₗ[k] V`. -/
@[expose] def FilteredPhiMod.gradedPhiMap (M : FilteredPhiMod k p V) (a : ℤ) (d : ℕ) :
    (∀ j : Fin (d + 1), M.gr (a + j.1)) →ₗ[k] V where
  toFun q := ∑ j : Fin (d + 1), M.grPhi (a + j.1) (q j)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
theorem FilteredPhiMod.gradedPhiMap_bijective [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ} (hb : M.HasWeightBounds a (a + d)) :
    Function.Bijective (M.gradedPhiMap a d) := by
  have hsurj : Function.Surjective (M.gradedPhiMap a d) := fun v ↦ by
    obtain ⟨q, rfl⟩ := M.divFrobMap_surjective hb v
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨fun j ↦ Submodule.Quotient.mk (s j), rfl⟩
  have hdim : Module.finrank k (∀ j : Fin (d + 1), M.gr (a + j.1)) = Module.finrank k V := by
    rw [Module.finrank_pi_fintype, ← M.sum_hodgeMult_eq_finrank hb]
    exact Finset.sum_bij (fun j _ ↦ a + (j.1 : ℤ))
      (fun j _ ↦ by have := j.2; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨(i - a).toNat, by simp only [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
        by simp only [Finset.mem_Icc] at hi; dsimp; omega⟩) (fun _ _ ↦ rfl)
  have hrk := LinearMap.finrank_range_add_finrank_ker (M.gradedPhiMap a d)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at hrk
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)), hsurj⟩
/-- **Canonical graded Frobenius isomorphism over char-`p` fields**. -/
@[expose] def FilteredPhiMod.gradedPhiEquiv [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ} (hb : M.HasWeightBounds a (a + d)) :
    (∀ j : Fin (d + 1), M.gr (a + j.1)) ≃ₗ[k] V :=
  LinearEquiv.ofBijective (M.gradedPhiMap a d) (M.gradedPhiMap_bijective hb)
@[simp] theorem FilteredPhiMod.gradedPhiEquiv_apply [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ} (hb : M.HasWeightBounds a (a + d))
    (q : ∀ j : Fin (d + 1), M.gr (a + j.1)) :
    M.gradedPhiEquiv hb q = ∑ j : Fin (d + 1), M.grPhi (a + j.1) (q j) := rfl
end CharPGradedEquiv
end FilteredPhiModSection
/-! ### 3. Fontaine–Laffaille Strictness Theorem, Kernels, Cokernels & SES Additivity -/
section StrictnessAndAbelianSection
variable {R : Type*} [CommRing R] {p : ℕ} {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
private theorem filRelMap_comp_filteredRestrict {F : DecreasingFiltration R A}
    {G : DecreasingFiltration R B} (p : ℕ) (a : ℤ) (d : ℕ) {f : A →ₗ[R] B}
    (hf : IsFilteredMap F G f) (y : FilRelDom F a d) (k : Fin (d + 1)) :
    (filRelMap G p a d (fun j ↦ filteredRestrict f hf (a + j.1 + 1) (y j)) k).1 =
      f (filRelMap F p a d y k).1 := by
  rw [filRelMap_apply_val, filRelMap_apply_val, map_sub]
  congr 1 <;> split_ifs <;> simp [filteredRestrict]
/-- Functorial induced map `Q(F) →ₗ[R] Q(G)` for a filtered linear map `f`. -/
@[expose] def divFrobQuotMap {F : DecreasingFiltration R A} {G : DecreasingFiltration R B}
    (p : ℕ) (a : ℤ) (d : ℕ) (f : A →ₗ[R] B) (hf : IsFilteredMap F G f) :
    DivFrobQuot F p a d →ₗ[R] DivFrobQuot G p a d :=
  Submodule.mapQ (LinearMap.range (filRelMap F p a d)) (LinearMap.range (filRelMap G p a d))
    { toFun := fun s k ↦ filteredRestrict f hf (a + k.1) (s k)
      map_add' := fun _ _ ↦ by funext k; ext; simp [filteredRestrict]
      map_smul' := fun _ _ ↦ by funext k; ext; simp [filteredRestrict] } <| by
        rintro _ ⟨y, rfl⟩
        exact ⟨fun k ↦ filteredRestrict f hf (a + k.1 + 1) (y k),
          funext fun k ↦ Subtype.ext (filRelMap_comp_filteredRestrict p a d hf y k)⟩
/-- **Fontaine–Laffaille Strictness Theorem (Prop. 1.8 / Thm. 1.10)** for `p`-nilpotent modules. -/
theorem FilteredPhiHom.isStrict [IsNoetherian R A] [IsArtinian R A]
    [IsNoetherian R B] [IsArtinian R B] {n : ℕ} (hpn : (p : R) ^ n = 0)
    {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B} (f : FilteredPhiHom M₁ M₂) :
    IsStrictFilteredMap M₁.toDecreasingFiltration M₂.toDecreasingFiltration f.toLinearMap := by
  obtain ⟨a, d, hb₁, hb₂⟩ :=
    M₁.toDecreasingFiltration.exists_common_weightBounds_nat M₂.toDecreasingFiltration
  let I := LinearMap.range f.toLinearMap
  have htop_im : (Submodule.map f.toLinearMap (M₁.fil a)).comap I.subtype = ⊤ := by
    rw [hb₁.2.1, Submodule.map_top]; exact Submodule.comap_subtype_self I
  let Fim : DecreasingFiltration R I :=
    ⟨fun i ↦ (Submodule.map f.toLinearMap (M₁.fil i)).comap I.subtype,
      fun _ _ hij ↦ Submodule.comap_mono (Submodule.map_mono (M₁.antitone hij)),
      ⟨a, htop_im⟩, ⟨a + d + 1, by ext ⟨_, _⟩; simp [hb₁.2.2]⟩⟩
  have hfI_fil : IsFilteredMap M₁.toDecreasingFiltration Fim f.toLinearMap.rangeRestrict :=
    fun _ _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx, congrArg Subtype.val hfx⟩
  have hsub_fil : IsFilteredMap Fim M₂.toDecreasingFiltration I.subtype :=
    fun i _ ⟨⟨_, _⟩, hm, h⟩ ↦ h ▸ f.map_fil i hm
  let q₁ := divFrobQuotMap (R := R) p a d f.toLinearMap.rangeRestrict hfI_fil
  let q₂ := divFrobQuotMap (R := R) p a d I.subtype hsub_fil
  let qf := divFrobQuotMap (R := R) p a d f.toLinearMap f.map_fil
  have hlen_rq₂ : Module.length R (LinearMap.range q₂) = Module.length R I := by
    have hq₁_surj : Function.Surjective q₁ := fun q ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      choose g hg using fun k : Fin (d + 1) ↦ (s k).2
      exact ⟨Submodule.Quotient.mk (fun k ↦ ⟨g k, (hg k).1⟩),
        congrArg Submodule.Quotient.mk (funext fun k ↦ Subtype.ext (Subtype.ext (hg k).2))⟩
    have hrg : LinearMap.range qf = LinearMap.range q₂ := by
      rw [← (LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl : q₂.comp q₁ = qf),
        LinearMap.range_comp, LinearMap.range_eq_top.mpr hq₁_surj, Submodule.map_top]
    let e₁ := M₁.divFrobEquiv hb₁; let e₂ := M₂.divFrobEquiv hb₂
    have hqf_eq : qf = e₂.symm.toLinearMap.comp (f.toLinearMap.comp e₁.toLinearMap) := by
      refine LinearMap.ext fun q ↦ e₂.injective ?_
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change ∑ k : Fin (d + 1), M₂.phi (a + k.1) ⟨f.toLinearMap (s k).1, _⟩ =
        e₂ (e₂.symm (f.toLinearMap (∑ k : Fin (d + 1), M₁.phi (a + k.1) (s k))))
      rw [LinearEquiv.apply_symm_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (f.map_phi (a + k.1) (s k)).symm
    rw [← hrg, hqf_eq, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e₁.surjective, Submodule.map_top]
    exact (e₂.symm.submoduleMap I).symm.length_eq
  have hq₂_inj : Function.Injective q₂ := fun _ _ hxy ↦
    inj_of_surj_eq_length q₂.rangeRestrict (LinearMap.surjective_rangeRestrict q₂)
      (by rw [length_divFrobQuot_eq Fim p htop_im, hlen_rq₂]) (Subtype.ext hxy)
  have hstep : ∀ j : ℕ, j ≤ d →
      Submodule.map f.toLinearMap (M₁.fil (a + j)) = I ⊓ M₂.fil (a + j) := fun j ↦ by
    induction j with
    | zero => intro _; simp [hb₁.2.1, hb₂.2.1, I]
    | succ j ih =>
      intro hjd; have hj_eq := ih (by omega)
      refine le_antisymm (le_inf (fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩) (f.map_fil (a + ↑(j + 1)))) ?_
      have htors : ∀ m : ℕ, ∀ y : B, y ∈ I ⊓ M₂.fil (a + ↑(j + 1)) →
          (p : R) ^ m • y = 0 → y ∈ Submodule.map f.toLinearMap (M₁.fil (a + ↑(j + 1))) := by
        intro m; induction m with
        | zero => intro y _ h0; rw [pow_zero, one_smul] at h0; rw [h0]; exact Submodule.zero_mem _
        | succ m ihm =>
          intro y ⟨hyI, hyfil⟩ hpm
          have hpy := ihm ((p : R) • y) ⟨Submodule.smul_mem _ _ hyI, Submodule.smul_mem _ _ hyfil⟩
            (by rw [smul_smul, ← pow_succ]; exact hpm)
          have hy_j : y ∈ Submodule.map f.toLinearMap (M₁.fil (a + j)) :=
            hj_eq.symm ▸ ⟨hyI, M₂.antitone (by omega) hyfil⟩
          let s : FilSum Fim a d := fun k ↦
            if h1 : k.1 = j then ⟨⟨y, hyI⟩, Fim.mem_of_eq (by omega) hy_j⟩
            else if h2 : k.1 = j + 1 then
              ⟨⟨-((p : R) • y), Submodule.neg_mem _ (Submodule.smul_mem _ _ hyI)⟩,
                Fim.mem_of_eq (by omega) (Submodule.neg_mem _ hpy)⟩ else 0
          have hq2s : q₂ (Submodule.Quotient.mk s) = 0 := by
            change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨fun r ↦ if hr : r.1 = j then ⟨y, M₂.mem_of_eq (by omega) hyfil⟩ else 0, ?_⟩
            funext ⟨k, hk⟩; ext
            change (filRelMap M₂.toDecreasingFiltration p a d _ ⟨k, hk⟩).1 = (s ⟨k, hk⟩).1.1
            rw [filRelMap_apply_val]; dsimp only [s]
            by_cases hk1 : k = j
            · subst hk1; by_cases h0 : 0 < k
              · simp [show k < d by omega, h0, show k - 1 ≠ k by omega]
              · simp [show k < d by omega, h0]
            · by_cases hk2 : k = j + 1
              · subst hk2; by_cases hlt : j + 1 < d <;> simp [hlt]
              · by_cases hlt : k < d <;> by_cases h0 : 0 < k <;>
                  simp [hk1, hk2, hlt, h0, show k - 1 ≠ j by omega]
          obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp
            (hq₂_inj (hq2s.trans (map_zero q₂).symm))
          have ht_zero := filRelMap_zero_below Fim p a d t j (by omega) fun r hr ↦ by
            rw [congrArg (fun u : FilSum Fim a d ↦ (u ⟨r, by omega⟩).1) ht]
            dsimp only [s]; simp [show r ≠ j by omega, show r ≠ j + 1 by omega]
          have hjt := congrArg (fun u : FilSum Fim a d ↦ (u ⟨j, by omega⟩).1.1) ht
          rw [congrArg Subtype.val (filRelMap_apply_val Fim p a d t ⟨j, by omega⟩)] at hjt
          have hjd' : j < d := by omega
          simp only [hjd', ↓reduceDIte, s, Submodule.coe_sub] at hjt
          have hy_eq : (t ⟨j, hjd'⟩).1.1 = y := by
            by_cases hj0 : 0 < j
            · simpa [hj0, ht_zero (j - 1) (by omega)] using hjt
            · simpa [hj0] using hjt
          exact hy_eq ▸ Fim.mem_of_eq (show a + (j : ℤ) + 1 = a + ↑(j + 1) by omega)
            (t ⟨j, hjd'⟩).2
      exact fun y hy ↦ htors n y hy (by rw [hpn, zero_smul])
  intro i
  by_cases hlt : i < a
  · rw [M₁.fil_eq_top_of_le hb₁.2.1 (by omega), M₂.fil_eq_top_of_le hb₂.2.1 (by omega)]; simp
  · by_cases hgt : a + d < i
    · rw [M₁.fil_eq_bot_of_ge hb₁.2.2 (by omega), M₂.fil_eq_bot_of_ge hb₂.2.2 (by omega)]; simp
    · rw [← (show a + ((i - a).toNat : ℤ) = i by omega)]; exact hstep (i - a).toNat (by omega)
theorem FilteredPhiHom.isStrict_zmod {n : ℕ} {A₁ B₁ : Type*}
    [AddCommGroup A₁] [Module (ZMod (p ^ n)) A₁] [Finite A₁]
    [AddCommGroup B₁] [Module (ZMod (p ^ n)) B₁] [Finite B₁]
    {M₁ : FilteredPhiMod (ZMod (p ^ n)) p A₁} {M₂ : FilteredPhiMod (ZMod (p ^ n)) p B₁}
    (f : FilteredPhiHom M₁ M₂) :
    IsStrictFilteredMap M₁.toDecreasingFiltration M₂.toDecreasingFiltration f.toLinearMap :=
  f.isStrict (n := n) (by norm_cast; exact ZMod.natCast_self (p ^ n))
theorem FilteredPhiHom.isStrict_field {k : Type*} [Field k] [CharP k p]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {M₁ : FilteredPhiMod k p V₁} {M₂ : FilteredPhiMod k p V₂} (f : FilteredPhiHom M₁ M₂) :
    IsStrictFilteredMap M₁.toDecreasingFiltration M₂.toDecreasingFiltration f.toLinearMap :=
  f.isStrict (n := 1) (by rw [pow_one, CharP.cast_eq_zero k p])
/-- Divided Frobenius on `ker(f)` restricted from `M₁`. -/
@[expose] def kerPhi {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    (f : FilteredPhiHom M₁ M₂) (i : ℤ) :
    (M₁.fil i).comap (LinearMap.ker f.toLinearMap).subtype →ₗ[R] LinearMap.ker f.toLinearMap where
  toFun x := ⟨M₁.phi i ⟨x.1.1, x.2⟩, by
    simp only [LinearMap.mem_ker]; rw [f.map_phi i ⟨x.1.1, x.2⟩]
    rw [(Subtype.ext x.1.2 : (⟨f.toLinearMap x.1.1, f.map_fil i ⟨x.1.1, x.2, rfl⟩⟩ : M₂.fil i) = 0),
      map_zero]⟩
  map_add' x y := Subtype.ext (map_add (M₁.phi i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
  map_smul' r x := Subtype.ext (map_smul (M₁.phi i) r ⟨x.1.1, x.2⟩)
/-- **Kernel filtered `φ`-module** on `ker(f)` with `Fil^i(ker f) = ker(f) ⊓ Fil^i M₁`. -/
@[expose] def FilteredPhiHom.kerMod [IsNoetherian R A] [IsArtinian R A]
    {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    (f : FilteredPhiHom M₁ M₂) : FilteredPhiMod R p (LinearMap.ker f.toLinearMap) where
  fil i := (M₁.fil i).comap (LinearMap.ker f.toLinearMap).subtype
  antitone _ _ hij := Submodule.comap_mono (M₁.antitone hij)
  exhaustive := let ⟨a, ha⟩ := M₁.exhaustive; ⟨a, by rw [ha, Submodule.comap_top]⟩
  separated := let ⟨b, hb⟩ := M₁.separated; ⟨b, by ext ⟨_, _⟩; simp [hb]⟩
  phi i := kerPhi f i
  phi_compat i x := Subtype.ext (M₁.phi_compat i ⟨x.1.1, x.2⟩)
  admissible := by
    obtain ⟨a, d, hb₁⟩ := M₁.toDecreasingFiltration.exists_weightBounds_nat
    let K := LinearMap.ker f.toLinearMap
    let FK : DecreasingFiltration R K :=
      ⟨fun i ↦ (M₁.fil i).comap K.subtype, fun _ _ hij ↦ Submodule.comap_mono (M₁.antitone hij),
        ⟨a, by rw [hb₁.2.1, Submodule.comap_top]⟩, ⟨a + d + 1, by ext ⟨_, _⟩; simp [hb₁.2.2]⟩⟩
    have hK_fil : IsFilteredMap FK M₁.toDecreasingFiltration K.subtype :=
      fun _ _ ⟨⟨_, _⟩, hx, h⟩ ↦ h ▸ hx
    let qK := divFrobQuotMap (R := R) p a d K.subtype hK_fil
    have hqK_inj : Function.Injective qK := by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
      have hy'0 : (fun k ↦ filteredRestrict f.toLinearMap f.map_fil (a + k.1 + 1) (y k) :
          FilRelDom M₂.toDecreasingFiltration a d) = 0 :=
        filRelMap_injective M₂.toDecreasingFiltration p a d <| by
          rw [map_zero]; funext k; ext
          rw [filRelMap_comp_filteredRestrict p a d f.map_fil y k,
            congrArg (fun u : FilSum M₁.toDecreasingFiltration a d ↦ (u k).1) hy]
          exact (s k).1.2
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨fun k ↦ ⟨⟨(y k).1, congrArg (fun u : FilRelDom _ a d ↦ (u k).1) hy'0⟩, (y k).2⟩, ?_⟩
      funext k; ext
      exact (filRelMap_comp_filteredRestrict p a d hK_fil _ k).symm.trans
        (congrArg (fun u : FilSum M₁.toDecreasingFiltration a d ↦ (u k).1) hy)
    let phiK : DivFrobQuot FK p a d →ₗ[R] K :=
      Submodule.liftQ (LinearMap.range (filRelMap FK p a d))
        { toFun := fun s ↦ ∑ k : Fin (d + 1), kerPhi f (a + k.1) (s k)
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] } <| by
        rintro _ ⟨y, rfl⟩; apply Subtype.ext
        have hc := LinearMap.congr_fun (M₁.divFrobSum_comp_filRelMap a d)
          (fun k ↦ filteredRestrict K.subtype hK_fil (a + k.1 + 1) (y k))
        change K.subtype (∑ k : Fin (d + 1), kerPhi f (a + k.1) (filRelMap FK p a d y k)) = 0
        rw [map_sum]; convert hc using 1
        exact Finset.sum_congr rfl fun k _ ↦ congrArg (M₁.phi (a + k.1))
          (Subtype.ext (filRelMap_comp_filteredRestrict p a d hK_fil y k).symm)
    have hphiK_inj : Function.Injective phiK := by
      have hcomm : K.subtype.comp phiK = (M₁.divFrobMap a d).comp qK := LinearMap.ext fun q ↦ by
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change K.subtype (∑ k : Fin (d + 1), kerPhi f (a + k.1) (s k)) = _; rw [map_sum]; rfl
      intro x y hxy; apply hqK_inj; apply (M₁.divFrobMap_bijective hb₁).1
      exact (LinearMap.congr_fun hcomm x).symm.trans
        ((congrArg K.subtype hxy).trans (LinearMap.congr_fun hcomm y))
    have hsurj := surj_of_inj_eq_length phiK hphiK_inj
      (length_divFrobQuot_eq FK p (by change (M₁.fil a).comap K.subtype = ⊤; rw [hb₁.2.1]; simp))
    rw [eq_top_iff]; intro x _
    obtain ⟨q, rfl⟩ := hsurj x; obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ∑ k : Fin (d + 1), kerPhi f (a + k.1) (s k) ∈ _
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem (a + k.1) ⟨s k, rfl⟩
/-- Restriction of `B → B ⧸ im(f)` to `Fil^i M₂`. -/
@[expose] def cokerRes {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    (f : FilteredPhiHom M₁ M₂) (i : ℤ) :
    M₂.fil i →ₗ[R] Submodule.map (LinearMap.range f.toLinearMap).mkQ (M₂.fil i) :=
  LinearMap.restrict (LinearMap.range f.toLinearMap).mkQ (p := M₂.fil i)
    (q := Submodule.map (LinearMap.range f.toLinearMap).mkQ (M₂.fil i)) fun x hx ↦ ⟨x, hx, rfl⟩
section CokerSec
variable [IsNoetherian R A] [IsArtinian R A] [IsNoetherian R B] [IsArtinian R B]
  {n : ℕ} (hpn : (p : R) ^ n = 0) {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
  (f : FilteredPhiHom M₁ M₂)
/-- Descended divided Frobenius on `π(Fil^i M₂)` (well-defined by strictness). -/
@[expose] def cokerPhi (i : ℤ) :
    Submodule.map (LinearMap.range f.toLinearMap).mkQ (M₂.fil i) →ₗ[R]
      (B ⧸ LinearMap.range f.toLinearMap) :=
  let e := (cokerRes f i).quotKerEquivOfSurjective (fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩)
  (Submodule.liftQ (LinearMap.ker (cokerRes f i))
    ((LinearMap.range f.toLinearMap).mkQ.comp (M₂.phi i)) fun x hx ↦ by
      obtain ⟨y, hy, hfy⟩ := (f.isStrict hpn i).ge
        ⟨(Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hx), x.2⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨M₁.phi i ⟨y, hy⟩, by rw [f.map_phi i ⟨y, hy⟩]; congr 1; exact Subtype.ext hfy⟩).comp
    e.symm.toLinearMap
theorem cokerPhi_mk (i : ℤ) (z : B) (hz : z ∈ M₂.fil i) :
    cokerPhi hpn f i ⟨(LinearMap.range f.toLinearMap).mkQ z, ⟨z, hz, rfl⟩⟩ =
      (LinearMap.range f.toLinearMap).mkQ (M₂.phi i ⟨z, hz⟩) := by
  let e := (cokerRes f i).quotKerEquivOfSurjective (fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩)
  have hsym : e.symm ⟨(LinearMap.range f.toLinearMap).mkQ z, ⟨z, hz, rfl⟩⟩ =
      Submodule.Quotient.mk ⟨z, hz⟩ := e.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  unfold cokerPhi; rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsym]; rfl
/-- **Cokernel filtered `φ`-module** on `B ⧸ im(f)` with quotient filtration `π(Fil^i M₂)`. -/
@[expose] def FilteredPhiHom.cokerMod :
    FilteredPhiMod R p (B ⧸ LinearMap.range f.toLinearMap) where
  fil i := Submodule.map (LinearMap.range f.toLinearMap).mkQ (M₂.fil i)
  antitone _ _ hij := Submodule.map_mono (M₂.antitone hij)
  exhaustive := let ⟨a, ha⟩ := M₂.exhaustive; ⟨a, by
    rw [ha, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]⟩
  separated := let ⟨b, hb⟩ := M₂.separated; ⟨b, by rw [hb, Submodule.map_bot]⟩
  phi i := cokerPhi hpn f i
  phi_compat i := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    rw [cokerPhi_mk hpn f i y (M₂.antitone (by omega) hy), cokerPhi_mk hpn f (i + 1) y hy,
      M₂.phi_compat i ⟨y, hy⟩, map_smul]
  admissible := by
    rw [eq_top_iff]; intro q _; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hle : (⨆ i : ℤ, LinearMap.range (M₂.phi i)) ≤
        Submodule.comap (LinearMap.range f.toLinearMap).mkQ
          (⨆ i : ℤ, LinearMap.range (cokerPhi hpn f i)) :=
      iSup_le fun i _ ⟨z, hz⟩ ↦ hz ▸ Submodule.mem_iSup_of_mem i
        ⟨⟨(LinearMap.range f.toLinearMap).mkQ z.1, ⟨z.1, z.2, rfl⟩⟩, cokerPhi_mk hpn f i z.1 z.2⟩
    rw [M₂.admissible] at hle; exact hle Submodule.mem_top
end CokerSec
section SESAdditivity
variable {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B} {M₃ : FilteredPhiMod R p C}
  (f : FilteredPhiHom M₁ M₂) (g : FilteredPhiHom M₂ M₃)
  (hf_inj : Function.Injective f.toLinearMap) (hg_surj : Function.Surjective g.toLinearMap)
  (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
include hf_inj hg_surj hex in
/-- **SES additivity of graded lengths**: `length(gr^i M₂) = length(gr^i M₁) + length(gr^i M₃)`. -/
theorem FilteredPhiHom.ses_length_gr_add [IsNoetherian R A] [IsArtinian R A]
    [IsNoetherian R B] [IsArtinian R B] [IsNoetherian R C] [IsArtinian R C]
    {n : ℕ} (hpn : (p : R) ^ n = 0) (i : ℤ) :
    Module.length R (M₂.gr i) = Module.length R (M₁.gr i) + Module.length R (M₃.gr i) :=
  length_gr_add_of_strict_ses hf_inj hg_surj hex (f.isStrict hpn) (g.isStrict hpn) i
include hf_inj hg_surj hex in
theorem FilteredPhiHom.ses_length_add :
    Module.length R B = Module.length R A + Module.length R C :=
  Module.length_eq_add_of_exact f.toLinearMap g.toLinearMap hf_inj hg_surj
    (LinearMap.exact_iff.mpr hex.symm)
end SESAdditivity
section FieldSES
variable {k : Type*} [Field k] [CharP k p] {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
  [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
  [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₃]
  {M₁ : FilteredPhiMod k p V₁} {M₂ : FilteredPhiMod k p V₂} {M₃ : FilteredPhiMod k p V₃}
  (f : FilteredPhiHom M₁ M₂) (g : FilteredPhiHom M₂ M₃)
  (hf_inj : Function.Injective f.toLinearMap) (hg_surj : Function.Surjective g.toLinearMap)
  (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
include hf_inj hg_surj hex in
/-- **SES additivity of Hodge–Tate multiplicities** over char-`p` fields. -/
theorem FilteredPhiHom.ses_hodgeMult_add (i : ℤ) :
    M₂.hodgeMult i = M₁.hodgeMult i + M₃.hodgeMult i :=
  hodgeMult_add_of_strict_ses hf_inj hg_surj hex f.isStrict_field g.isStrict_field i
include hf_inj hg_surj hex in
/-- **SES additivity of Hodge numbers** `t_H(M₂) = t_H(M₁) + t_H(M₃)`. -/
theorem FilteredPhiHom.ses_hodgeNumber_add (a b : ℤ) :
    M₂.hodgeNumber a b = M₁.hodgeNumber a b + M₃.hodgeNumber a b := by
  unfold DecreasingFiltration.hodgeNumber; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [f.ses_hodgeMult_add g hf_inj hg_surj hex i]; push_cast; ring
end FieldSES
end StrictnessAndAbelianSection
/-! ### 4. Tate Twists `M(r)` and Duals `M^∨`, `M^∨(w)` -/
section TwistAndDualSection
variable {R : Type*} [CommRing R] {p : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
/-- **Tate twist `M(r)`**: `Fil^i (M(r)) = Fil^{i - r} M` and `φ_i^{M(r)} = φ_{i - r}^M`. -/
@[expose] def FilteredPhiMod.twist (M : FilteredPhiMod R p A) (r : ℤ) : FilteredPhiMod R p A where
  fil i := M.fil (i - r)
  antitone _ _ hij := M.antitone (by omega)
  exhaustive := let ⟨a, ha⟩ := M.exhaustive; ⟨a + r, by simpa using ha⟩
  separated := let ⟨b, hb⟩ := M.separated; ⟨b + r, by simpa using hb⟩
  phi i := M.phi (i - r)
  phi_compat i x := by
    have h := M.phi_compat (i - r) ⟨x.1, M.mem_of_eq (by omega) x.2⟩
    rwa [M.phi_congr (show (i - r) + 1 = i + 1 - r by omega)] at h
  admissible := by
    rw [eq_top_iff, ← M.admissible]; refine iSup_le fun j ↦ ?_
    have hle := le_iSup (fun i : ℤ ↦ LinearMap.range (M.phi (i - r))) (j + r)
    rwa [add_sub_cancel_right] at hle
@[simp] theorem FilteredPhiMod.twist_fil (M : FilteredPhiMod R p A) (r i : ℤ) :
    (M.twist r).fil i = M.fil (i - r) := rfl
theorem FilteredPhiMod.twist_hasWeightBounds (M : FilteredPhiMod R p A) {a b : ℤ}
    (hb : M.HasWeightBounds a b) (r : ℤ) : (M.twist r).HasWeightBounds (a + r) (b + r) :=
  ⟨by have := hb.1; omega, by rw [twist_fil, add_sub_cancel_right]; exact hb.2.1,
    by rw [twist_fil, show b + r + 1 - r = b + 1 by omega]; exact hb.2.2⟩
theorem FilteredPhiMod.twist_hodgeMult {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] (M : FilteredPhiMod k p V) (r i : ℤ) :
    (M.twist r).hodgeMult i = M.hodgeMult (i - r) := by
  unfold DecreasingFiltration.hodgeMult DecreasingFiltration.gr
  change Module.finrank k (M.fil (i - r) ⧸ (M.fil (i + 1 - r)).comap (M.fil (i - r)).subtype) = _
  rw [show i + 1 - r = (i - r) + 1 by omega]
theorem FilteredPhiMod.twist_hodgeNumber {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) {a b : ℤ} (hb : M.HasWeightBounds a b) (r : ℤ) :
    (M.twist r).hodgeNumber (a + r) (b + r) = M.hodgeNumber a b + r * (Module.finrank k V : ℤ) := by
  unfold DecreasingFiltration.hodgeNumber
  have hbij : ∑ i ∈ Finset.Icc (a + r) (b + r), i * ((M.twist r).hodgeMult i : ℤ) =
      ∑ j ∈ Finset.Icc a b, (j + r) * (M.hodgeMult j : ℤ) :=
    Finset.sum_bij (fun i _ ↦ i - r) (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j + r, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      (fun i _ ↦ by rw [M.twist_hodgeMult r i]; ring)
  rw [hbij, show ∑ j ∈ Finset.Icc a b, (j + r) * (M.hodgeMult j : ℤ) =
    ∑ j ∈ Finset.Icc a b, j * (M.hodgeMult j : ℤ) + r * ∑ j ∈ Finset.Icc a b, (M.hodgeMult j : ℤ)
    by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Nat.cast_sum, M.sum_hodgeMult_eq_finrank hb]
/-- Orthogonal dual filtration `Fil^i (M^∨) = (Fil^{1 - i} M)^⊥`. -/
@[expose] def DecreasingFiltration.dualFiltration (F : DecreasingFiltration R A) :
    DecreasingFiltration R (Module.Dual R A) where
  fil i := (F.fil (1 - i)).dualAnnihilator
  antitone _ _ hij := Submodule.dualAnnihilator_anti (F.antitone (by omega))
  exhaustive := let ⟨b, hb⟩ := F.separated; ⟨1 - b, by rw [show 1 - (1 - b) = b by omega, hb]; simp⟩
  separated := let ⟨a, ha⟩ := F.exhaustive; ⟨1 - a, by
    rw [show 1 - (1 - a) = a by omega, ha]; ext α
    simp only [Submodule.mem_dualAnnihilator, Submodule.mem_top, forall_const, Submodule.mem_bot]
    exact ⟨fun h0 ↦ LinearMap.ext h0, fun h0 x ↦ by rw [h0]; rfl⟩⟩
theorem DecreasingFiltration.dualFiltration_hasWeightBounds (F : DecreasingFiltration R A)
    {a b : ℤ} (hb : F.HasWeightBounds a b) : F.dualFiltration.HasWeightBounds (-b) (-a) := by
  refine ⟨by have := hb.1; omega, ?_, ?_⟩
  · change (F.fil (1 - -b)).dualAnnihilator = ⊤; rw [show 1 - (-b) = b + 1 by omega, hb.2.2]; simp
  · change (F.fil (1 - (-a + 1))).dualAnnihilator = ⊥
    rw [show 1 - (-a + 1) = a by omega, hb.2.1]; ext α
    simp only [Submodule.mem_dualAnnihilator, Submodule.mem_top, forall_const, Submodule.mem_bot]
    exact ⟨fun h0 ↦ LinearMap.ext h0, fun h0 x ↦ by rw [h0]; rfl⟩
section FieldDual
variable {k : Type*} [Field k] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V]
private theorem phi_eq_zero_of_not_bounds (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) {j : ℤ} (hj : ¬ (a ≤ j ∧ j ≤ a + d)) (x : M.fil j) :
    M.phi j x = 0 := by
  by_cases hlt : j < a
  · have hc := M.phi_compat j ⟨x.1, by rw [M.fil_eq_top_of_le hb.2.1 (by omega)]; trivial⟩
    rwa [CharP.cast_eq_zero k p, zero_smul] at hc
  · have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp
      ((M.fil_eq_bot_of_ge hb.2.2 (by omega : a + d + 1 ≤ j)) ▸ x.2))
    rw [hx0, map_zero]
variable [FiniteDimensional k V]
/-- Graded functional induced by `α ∈ Fil^i(M^∨) = (Fil^{1 - i} M)^⊥` on `gr^{-i} M`. -/
@[expose] def dualGrEval (M : FilteredPhiMod k p V) (i : ℤ) :
    M.dualFiltration.fil i →ₗ[k] (M.gr (-i) →ₗ[k] k) where
  toFun α := Submodule.liftQ ((M.fil (-i + 1)).comap (M.fil (-i)).subtype)
    (α.1.comp (M.fil (-i)).subtype) fun x hx ↦
      (Submodule.mem_dualAnnihilator α.1).mp α.2 x.1 (M.mem_of_eq (by omega) hx)
  map_add' _ _ := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  map_smul' _ _ := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
/-- Dual divided Frobenius `φ_i^{M^∨}` defined via `gradedPhiEquiv`. -/
@[expose] def dualPhiOfBounds (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) (i : ℤ) : M.dualFiltration.fil i →ₗ[k] Module.Dual k V :=
  if h : a ≤ -i ∧ -i ≤ a + d then
    let idx : Fin (d + 1) := ⟨(-i - a).toNat, by omega⟩
    let ev : (∀ j : Fin (d + 1), M.gr (a + j.1)) →ₗ[k] M.gr (a + idx.1) :=
      { toFun := fun q ↦ q idx, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let proj : V →ₗ[k] M.gr (-i) := (M.toDecreasingFiltration.grCast
      (show a + (idx.1 : ℤ) = -i by simp only [idx]; omega)).comp
      (ev.comp (M.gradedPhiEquiv hb).symm.toLinearMap)
    { toFun := fun α ↦ (dualGrEval M i α).comp proj
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  else 0
private theorem dualPhiOfBounds_apply_phi (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) (i j : ℤ) (α : M.dualFiltration.fil i) (x : M.fil j) :
    dualPhiOfBounds M hb i α (M.phi j x) = if j = -i then α.1 x.1 else 0 := by
  by_cases hj : a ≤ j ∧ j ≤ a + d
  · let r : Fin (d + 1) := ⟨(j - a).toNat, by omega⟩
    have hr : a + (r.1 : ℤ) = j := by simp only [r]; omega
    let q : ∀ t : Fin (d + 1), M.gr (a + t.1) := fun t ↦ if ht : t = r then
      M.toDecreasingFiltration.grCast (show j = a + t.1 by rw [ht, hr]) (Submodule.Quotient.mk x)
      else 0
    have hphi : M.phi j x = M.gradedPhiEquiv hb q := by
      rw [FilteredPhiMod.gradedPhiEquiv_apply, Finset.sum_eq_single r
        (fun t _ ht ↦ by simp [q, ht]) (by simp)]
      simpa [q] using M.phi_congr hr.symm x
    rw [hphi]; unfold dualPhiOfBounds
    by_cases h1 : a ≤ -i ∧ -i ≤ a + d
    · simp only [h1.1, h1.2, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      by_cases h2 : j = -i
      · subst h2; simp only [↓reduceIte]
        rw [show q ⟨(-i - a).toNat, by omega⟩ = M.toDecreasingFiltration.grCast
            (show -i = a + (⟨(-i - a).toNat, by omega⟩ : Fin (d + 1)).1 by omega)
            (Submodule.Quotient.mk x) by
          simp [q, show (⟨(-i - a).toNat, by omega⟩ : Fin (d + 1)) = r from Fin.ext rfl],
          DecreasingFiltration.grCast_mkQ, DecreasingFiltration.grCast_mkQ]; rfl
      · simp only [h2, ↓reduceIte]
        have hne : (⟨(-i - a).toNat, by omega⟩ : Fin (d + 1)) ≠ r := fun heq ↦
          h2 (by have := congrArg Fin.val heq; simp only [r] at this; omega)
        rw [show q ⟨(-i - a).toNat, by omega⟩ = 0 by simp [q, hne], map_zero, map_zero]
    · simp only [h1, ↓reduceDIte, LinearMap.zero_apply]; split_ifs with h2
      · exact absurd (h2 ▸ hj) h1
      · rfl
  · rw [phi_eq_zero_of_not_bounds M hb hj x, map_zero]; split_ifs with hji
    · subst hji; by_cases hlt : -i < a
      · exact ((Submodule.mem_dualAnnihilator α.1).mp α.2 x.1
          (by rw [M.fil_eq_top_of_le hb.2.1 (by omega)]; trivial)).symm
      · have hx0 : x.1 = 0 := (Submodule.mem_bot k).mp
          ((M.fil_eq_bot_of_ge hb.2.2 (by omega : a + d + 1 ≤ -i)) ▸ x.2)
        rw [hx0, map_zero]
    · rfl
/-- **Dual filtered `φ`-module `M^∨`** over a char-`p` field `k`. -/
@[expose] def FilteredPhiMod.dual (M : FilteredPhiMod k p V) :
    FilteredPhiMod k p (Module.Dual k V) where
  toDecreasingFiltration := M.dualFiltration
  phi := dualPhiOfBounds M M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose_spec
  phi_compat i α := by
    rw [CharP.cast_eq_zero k p, zero_smul]; refine M.eq_of_comp_phi fun j x ↦ ?_
    rw [dualPhiOfBounds_apply_phi]; split_ifs with hji
    · subst hji; exact (Submodule.mem_dualAnnihilator α.1).mp α.2 x.1 (M.mem_of_eq (by omega) x.2)
    · rfl
  admissible := by
    set a := M.toDecreasingFiltration.exists_weightBounds_nat.choose
    set d := M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose
    set hb : M.HasWeightBounds a (a + d) :=
      M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose_spec
    rw [eq_top_iff]; intro β _
    choose α hα using fun j : Fin (d + 1) ↦ LinearMap.exists_extend (β.comp (M.phi (a + j.1)))
    have hα_mem : ∀ j : Fin (d + 1), α j ∈ M.dualFiltration.fil (-(a + j.1)) := fun j ↦ by
      rw [show M.dualFiltration.fil (-(a + j.1)) =
        (M.fil (1 - -(a + j.1))).dualAnnihilator from rfl, Submodule.mem_dualAnnihilator]
      intro x hx; have hx' : x ∈ M.fil (a + j.1 + 1) := M.mem_of_eq (by omega) hx
      have hc := LinearMap.congr_fun (hα j) ⟨x, M.antitone (by omega) hx'⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hc
      rw [hc, M.phi_compat (a + j.1) ⟨x, hx'⟩, CharP.cast_eq_zero k p, zero_smul, map_zero]
    have hsum : ∑ j : Fin (d + 1), dualPhiOfBounds M hb (-(a + j.1)) ⟨α j, hα_mem j⟩ = β := by
      refine M.eq_of_comp_phi fun i x ↦ ?_
      rw [LinearMap.sum_apply]; simp_rw [dualPhiOfBounds_apply_phi]
      by_cases hi : a ≤ i ∧ i ≤ a + d
      · let r : Fin (d + 1) := ⟨(i - a).toNat, by omega⟩
        have hr : a + (r.1 : ℤ) = i := by simp only [r]; omega
        rw [Finset.sum_eq_single r (fun j _ hjr ↦ by
          split_ifs with hji
          · exact absurd (Fin.ext (by omega)) hjr
          · rfl) (by simp)]
        simp only [neg_neg, hr, ↓reduceIte]
        have hc := LinearMap.congr_fun (hα r) ⟨x.1, M.mem_of_eq hr.symm x.2⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hc; rw [hc, M.phi_congr hr]
      · rw [phi_eq_zero_of_not_bounds M hb hi x, map_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with hji
          · exact absurd (by omega : a ≤ i ∧ i ≤ a + d) hi
          · rfl
    rw [← hsum]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.mem_iSup_of_mem (-(a + j.1)) ⟨⟨α j, hα_mem j⟩, rfl⟩
/-- **Twisted dual `M^∨(w)`**: shifts dual weights `[-b, -a]` to `[w - b, w - a]`. -/
@[expose] def FilteredPhiMod.twistedDual (M : FilteredPhiMod k p V) (w : ℤ) :
    FilteredPhiMod k p (Module.Dual k V) := M.dual.twist w
@[simp] theorem FilteredPhiMod.dual_fil (M : FilteredPhiMod k p V) (i : ℤ) :
    M.dual.fil i = (M.fil (1 - i)).dualAnnihilator := rfl
/-- **Dual Frobenius pairing identity**: `(φ_i^{M^∨} α)(φ_j^M x) = α(x)` if `j = -i`, else `0`. -/
theorem FilteredPhiMod.dual_phi_pairing (M : FilteredPhiMod k p V) (i j : ℤ)
    (α : M.dual.fil i) (x : M.fil j) :
    M.dual.phi i α (M.phi j x) = if j = -i then α.1 x.1 else 0 :=
  dualPhiOfBounds_apply_phi M _ i j α x
/-- **Hodge–Tate multiplicity reflection under duality**: `h_i(M^∨) = h_{-i}(M)`. -/
theorem FilteredPhiMod.dual_hodgeMult (M : FilteredPhiMod k p V) (i : ℤ) :
    M.dual.hodgeMult i = M.hodgeMult (-i) := by
  have h1 := M.dual.finrank_fil_eq_add_hodgeMult i; have h2 := M.finrank_fil_eq_add_hodgeMult (-i)
  have ha1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (M.fil (1 - i))
  have ha2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (M.fil (1 - (i + 1)))
  rw [show 1 - (i + 1) = -i by omega] at ha2; rw [show 1 - i = -i + 1 by omega] at ha1
  rw [M.dual_fil, M.dual_fil, show 1 - (i + 1) = -i by omega, show 1 - i = -i + 1 by omega] at h1
  omega
/-- **Hodge number negation under duality**: `t_H(M^∨) = -t_H(M)`. -/
theorem FilteredPhiMod.dual_hodgeNumber (M : FilteredPhiMod k p V) (a b : ℤ) :
    M.dual.hodgeNumber (-b) (-a) = -M.hodgeNumber a b := by
  unfold DecreasingFiltration.hodgeNumber; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun i _ ↦ -i) (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    (fun i _ ↦ by rw [M.dual_hodgeMult i]; ring)
theorem FilteredPhiMod.twistedDual_hodgeNumber (M : FilteredPhiMod k p V) {a b : ℤ}
    (hb : M.HasWeightBounds a b) (w : ℤ) :
    (M.twistedDual w).hodgeNumber (w - b) (w - a) =
      w * (Module.finrank k V : ℤ) - M.hodgeNumber a b := by
  have htw := M.dual.twist_hodgeNumber
    (M.toDecreasingFiltration.dualFiltration_hasWeightBounds hb) w
  rw [show -b + w = w - b by omega, show -a + w = w - a by omega, M.dual_hodgeNumber a b,
    Subspace.dual_finrank_eq] at htw
  change (M.dual.twist w).hodgeNumber (w - b) (w - a) = _; rw [htw]; ring
end FieldDual
end TwistAndDualSection
/-! ### 5. Hodge Polygon, Newton Polygon, and Mazur's Inequality (`t_H ≤ t_N`) -/
section MazurPolygonSection
/-- **Hodge polygon** `P_H(w; k) = ∑_{j < k} w(j)` for `w : Fin d → ℕ`. -/
@[expose] def hodgePolygon {d : ℕ} (w : Fin d → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j ↦ j.1 < k), w j
theorem hodgePolygon_self {d : ℕ} (w : Fin d → ℕ) : hodgePolygon w d = ∑ j : Fin d, w j := by
  unfold hodgePolygon; congr 1; ext j; simp
theorem hodgePolygon_succ {d : ℕ} (w : Fin d → ℕ) {k : ℕ} (hk : k < d) :
    hodgePolygon w (k + 1) = hodgePolygon w k + w ⟨k, hk⟩ := by
  unfold hodgePolygon
  rw [show (Finset.univ : Finset (Fin d)).filter (fun j ↦ j.1 < k + 1) =
    insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin d)).filter (fun j ↦ j.1 < k)) by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega, Finset.sum_insert (by simp), add_comm]
theorem hodgePolygon_le_sum_subset {d : ℕ} {w : Fin d → ℕ} (hw : Monotone w)
    (s : Finset (Fin d)) : hodgePolygon w s.card ≤ ∑ j ∈ s, w j := by
  induction hk : s.card generalizing s with
  | zero => rw [Finset.card_eq_zero.mp hk]; simp [hodgePolygon]
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne; have hm : m ∈ s := Finset.max'_mem s hne
    have hkd : k < d := by have := Finset.card_le_univ s; rw [Fintype.card_fin] at this; omega
    have hmk : k ≤ m.1 := by
      let f : Fin (m.1 + 1) → Fin d := fun i ↦ ⟨i.1, by omega⟩
      have hc := Finset.card_le_card (s := s) (t := Finset.image f Finset.univ) fun j hj ↦
        Finset.mem_image.mpr ⟨⟨j.1, Nat.lt_succ_of_le (Finset.le_max' s j hj)⟩,
          Finset.mem_univ _, Fin.ext rfl⟩
      rw [hk, Finset.card_image_of_injective Finset.univ
        (fun _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [hodgePolygon_succ w hkd, ← Finset.add_sum_erase s w hm, add_comm (w m)]
    exact add_le_add (ih _ (by rw [Finset.card_erase_of_mem hm, hk]; omega))
      (hw (show (⟨k, hkd⟩ : Fin d) ≤ m from hmk))
theorem hodgePolygon_convex {d : ℕ} {w : Fin d → ℕ} (hw : Monotone w)
    {j₁ k j₂ : ℕ} (h1 : j₁ ≤ k) (h2 : k ≤ j₂) (h3 : j₂ ≤ d) :
    (j₂ - j₁) * hodgePolygon w k ≤
      (j₂ - k) * hodgePolygon w j₁ + (k - j₁) * hodgePolygon w j₂ := by
  have hseg : ∀ a b : ℕ, a ≤ b → b ≤ d →
      hodgePolygon w a + ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b), w i =
        hodgePolygon w b := fun a b hab _ ↦ by
    unfold hodgePolygon
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ hlt hge ↦ by omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard : ∀ a b : ℕ, a ≤ b → b ≤ d →
      (Finset.univ.filter (fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b)).card = b - a := fun a b _ hbd ↦
    (Finset.card_bij (fun i _ ↦ i.1) (fun _ h ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, by have := (Finset.mem_Ico.mp hn).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)).trans
      (Nat.card_Ico a b)
  by_cases hk : k = j₁ ∨ k = j₂
  · rcases hk with rfl | rfl <;> simp
  · have hkd : k < d := by omega
    have hup : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j₁ ≤ i.1 ∧ i.1 < k), w i ≤
        (k - j₁) * w ⟨k, hkd⟩ :=
      (Finset.sum_le_sum fun i hi ↦ hw (le_of_lt (Finset.mem_filter.mp hi).2.2)).trans
        (by rw [Finset.sum_const, hcard j₁ k h1 (by omega), smul_eq_mul])
    have hlo : (j₂ - k) * w ⟨k, hkd⟩ ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1 ∧ i.1 < j₂), w i :=
      (by rw [Finset.sum_const, hcard k j₂ h2 h3, smul_eq_mul] : (j₂ - k) * w ⟨k, hkd⟩ =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1 ∧ i.1 < j₂), w ⟨k, hkd⟩).le.trans
        (Finset.sum_le_sum fun i hi ↦ hw (Finset.mem_filter.mp hi).2.1)
    have hcross := (Nat.mul_le_mul_left (j₂ - k) hup).trans
      ((by ring : (j₂ - k) * ((k - j₁) * w ⟨k, hkd⟩) = (k - j₁) * ((j₂ - k) * w ⟨k, hkd⟩)).le.trans
        (Nat.mul_le_mul_left (k - j₁) hlo))
    have hs1 := hseg j₁ k h1 (by omega); have hs2 := hseg k j₂ h2 h3
    zify [h1, h2, le_trans h1 h2] at hcross hs1 hs2 ⊢; nlinarith
/-- A **strongly divisible filtered `φ`-lattice** of rank `d` over `ℤ_[p]`. -/
structure StronglyDivisibleLattice (p : ℕ) [Fact p.Prime] (d : ℕ) where
  /-- Non-decreasing Hodge–Tate weights `w : Fin d → ℕ`. -/
  weights : Fin d → ℕ
  /-- Monotonicity `w_0 ≤ ... ≤ w_{d-1}`. -/
  weights_mono : Monotone weights
  /-- Divided Frobenius matrix `U ∈ M_d(ℤ_[p])`. -/
  unitMatrix : Matrix (Fin d) (Fin d) ℤ_[p]
  /-- Strong divisibility (admissibility): `IsUnit U.det`. -/
  isUnit_det : IsUnit unitMatrix.det
/-- Frobenius matrix `U · diag(p^{w_1}, ..., p^{w_d}) ∈ M_d(ℤ_[p])`. -/
@[expose] def frobMatrixOf (p : ℕ) [Fact p.Prime] {d : ℕ} (w : Fin d → ℕ)
    (U : Matrix (Fin d) (Fin d) ℤ_[p]) : Matrix (Fin d) (Fin d) ℤ_[p] :=
  U * Matrix.diagonal (fun j ↦ (p : ℤ_[p]) ^ w j)
/-- The Frobenius matrix `U · diag(p^{w_1}, ..., p^{w_d})` of a strongly divisible lattice `L`. -/
abbrev StronglyDivisibleLattice.frobMatrix {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : StronglyDivisibleLattice p d) : Matrix (Fin d) (Fin d) ℤ_[p] :=
  frobMatrixOf p L.weights L.unitMatrix
section PadicMazur
variable {p : ℕ} [Fact p.Prime] {d : ℕ}
theorem pow_hodgePolygon_dvd_principal_minor {w : Fin d → ℕ} (hw : Monotone w)
    (U : Matrix (Fin d) (Fin d) ℤ_[p]) (s : Finset (Fin d)) :
    (p : ℤ_[p]) ^ hodgePolygon w s.card ∣
      ((frobMatrixOf p w U).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
  have hsub : (frobMatrixOf p w U).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d) =
      (U.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)) *
        Matrix.diagonal (fun j : s ↦ (p : ℤ_[p]) ^ w j.1) := by
    ext i j; simp [frobMatrixOf, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ_[p]) (hodgePolygon_le_sum_subset hw s)) _
/-- **Mazur's Divisibility Theorem**: `p^{P_H(w; k)} ∣ [X^{d - k}] charpoly (U · diag(p^w))`. -/
theorem pow_hodgePolygon_dvd_charpoly_coeff {w : Fin d → ℕ} (hw : Monotone w)
    (U : Matrix (Fin d) (Fin d) ℤ_[p]) {k : ℕ} (hk : k ≤ d) :
    (p : ℤ_[p]) ^ hodgePolygon w k ∣ (frobMatrixOf p w U).charpoly.coeff (d - k) := by
  have hcf := Matrix.charpoly_coeff_eq_sum_minors (frobMatrixOf p w U) k (by simpa using hk)
  simp only [Fintype.card_fin] at hcf; rw [hcf]
  exact dvd_mul_of_dvd_right (Finset.dvd_sum fun s hs ↦ by
    rw [← (Finset.mem_powersetCard.mp hs).2]; exact pow_hodgePolygon_dvd_principal_minor hw U s) _
/-- **Mazur's Valuation Inequality**: `P_H(w; k) ≤ v_p(c_k)` for nonzero `c_k`. -/
theorem hodgePolygon_le_valuation_charpoly_coeff {w : Fin d → ℕ} (hw : Monotone w)
    (U : Matrix (Fin d) (Fin d) ℤ_[p]) {k : ℕ} (hk : k ≤ d)
    (hne : (frobMatrixOf p w U).charpoly.coeff (d - k) ≠ 0) :
    hodgePolygon w k ≤ ((frobMatrixOf p w U).charpoly.coeff (d - k)).valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation _ hne _).mp
    (Ideal.mem_span_singleton.mpr (pow_hodgePolygon_dvd_charpoly_coeff hw U hk))
/-- **Mazur's Hodge–Newton Polygon Inequality**: every Newton chord lies on or above `P_H`. -/
theorem hodgePolygon_le_newtonChord {w : Fin d → ℕ} (hw : Monotone w)
    (U : Matrix (Fin d) (Fin d) ℤ_[p]) {j₁ k j₂ : ℕ} (h1 : j₁ ≤ k) (h2 : k ≤ j₂) (h3 : j₂ ≤ d)
    (hne₁ : (frobMatrixOf p w U).charpoly.coeff (d - j₁) ≠ 0)
    (hne₂ : (frobMatrixOf p w U).charpoly.coeff (d - j₂) ≠ 0) :
    (j₂ - j₁) * hodgePolygon w k ≤
      (j₂ - k) * ((frobMatrixOf p w U).charpoly.coeff (d - j₁)).valuation +
      (k - j₁) * ((frobMatrixOf p w U).charpoly.coeff (d - j₂)).valuation :=
  (hodgePolygon_convex hw h1 h2 h3).trans <| add_le_add
    (Nat.mul_le_mul_left _ (hodgePolygon_le_valuation_charpoly_coeff hw U (by omega) hne₁))
    (Nat.mul_le_mul_left _ (hodgePolygon_le_valuation_charpoly_coeff hw U h3 hne₂))
theorem det_frobMatrixOf (w : Fin d → ℕ) (U : Matrix (Fin d) (Fin d) ℤ_[p]) :
    (frobMatrixOf p w U).det = U.det * (p : ℤ_[p]) ^ hodgePolygon w d := by
  rw [frobMatrixOf, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    hodgePolygon_self]
theorem hodgeNumber_le_valuation_det (w : Fin d → ℕ) (U : Matrix (Fin d) (Fin d) ℤ_[p])
    (hdet : U.det ≠ 0) : hodgePolygon w d ≤ (frobMatrixOf p w U).det.valuation := by
  rw [det_frobMatrixOf, mul_comm, PadicInt.valuation_p_pow_mul _ _ hdet]; exact Nat.le_add_right _ _
/-- **Admissibility characterization via Mazur endpoint equality**: `t_N = t_H ↔ IsUnit U.det`. -/
theorem valuation_det_eq_hodgeNumber_iff_isUnit (w : Fin d → ℕ) (U : Matrix (Fin d) (Fin d) ℤ_[p])
    (hdet : U.det ≠ 0) : (frobMatrixOf p w U).det.valuation = hodgePolygon w d ↔ IsUnit U.det := by
  rw [det_frobMatrixOf, mul_comm, PadicInt.valuation_p_pow_mul _ _ hdet]
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hdet,
      show U.det.valuation = 0 by omega]; simp
  · have hn1 := PadicInt.isUnit_iff.mp hu
    rw [PadicInt.norm_eq_zpow_neg_valuation hdet] at hn1
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hv0 : U.det.valuation = 0 := by
      by_contra hne
      exact ne_of_lt (zpow_lt_one_of_neg₀ hp1 (by omega : (-(U.det.valuation : ℤ)) < 0)) hn1
    omega
/-- **Exact Mazur endpoint equality** for strongly divisible lattices: `t_N(L) = t_H(L)`. -/
theorem StronglyDivisibleLattice.valuation_det_eq_hodgeNumber (L : StronglyDivisibleLattice p d) :
    L.frobMatrix.det.valuation = hodgePolygon L.weights d :=
  (valuation_det_eq_hodgeNumber_iff_isUnit L.weights L.unitMatrix L.isUnit_det.ne_zero).mpr
    L.isUnit_det
end PadicMazur
end MazurPolygonSection
/-! ### 6. Explicit Matrix Constructors, Concrete Realizations (`p = 5, 7`), and Counterexamples -/
section ConcreteRealizationsSection
/-- Coordinate-weight decreasing filtration `Fil^i (Fin d → R) = { v | ∀ j, w j < i → v j = 0 }`. -/
@[expose] def coordWeightFiltration (R : Type*) [CommRing R] {d : ℕ} (w : Fin d → ℤ) :
    DecreasingFiltration R (Fin d → R) where
  fil i :=
    { carrier := { v | ∀ j : Fin d, w j < i → v j = 0 }
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ ha j hj ↦ by simp [ha j hj] }
  antitone _ _ hij _ hv j hj := hv j (lt_of_lt_of_le hj hij)
  exhaustive := ⟨(insert (0 : ℤ) (Finset.univ.image w)).min' (Finset.insert_nonempty _ _),
    eq_top_iff.mpr fun _ _ j hj ↦ absurd hj (not_lt.mpr (Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ j)))))⟩
  separated := ⟨(insert (0 : ℤ) (Finset.univ.image w)).max' (Finset.insert_nonempty _ _) + 1,
    eq_bot_iff.mpr fun _ hv ↦ funext fun j ↦ hv j (by
      have := Finset.le_max' (insert (0 : ℤ) (Finset.univ.image w)) (w j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ j))); omega)⟩
theorem coordWeightFiltration_hasWeightBounds (R : Type*) [CommRing R] {d : ℕ} (w : Fin d → ℤ)
    {a b : ℤ} (hab : a ≤ b) (hw : ∀ j : Fin d, a ≤ w j ∧ w j ≤ b) :
    (coordWeightFiltration R w).HasWeightBounds a b :=
  ⟨hab, eq_top_iff.mpr fun _ _ j hj ↦ absurd hj (not_lt.mpr (hw j).1),
    eq_bot_iff.mpr fun _ hv ↦ funext fun j ↦ hv j (by have := (hw j).2; omega)⟩
theorem coordWeightFiltration_hodgeMult (k : Type*) [Field k] {d : ℕ} (w : Fin d → ℤ) (i : ℤ) :
    (coordWeightFiltration k w).hodgeMult i =
      ((Finset.univ : Finset (Fin d)).filter (fun j ↦ w j = i)).card := by
  let F := coordWeightFiltration k w
  let S := (Finset.univ : Finset (Fin d)).filter (fun j ↦ w j = i)
  let proj : F.fil i →ₗ[k] (S → k) := ⟨⟨fun v j ↦ v.1 j.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hker : LinearMap.ker proj = (F.fil (i + 1)).comap (F.fil i).subtype := by
    ext ⟨v, hv⟩; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, proj,
      LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    change (∀ j : S, v j.1 = 0) ↔ (∀ j : Fin d, w j < i + 1 → v j = 0)
    exact ⟨fun h j hj ↦ if hlt : w j < i then hv j hlt
        else h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩,
      fun h ⟨j, hj⟩ ↦ h j (by have := (Finset.mem_filter.mp hj).2; omega)⟩
  have hsurj : Function.Surjective proj := fun c ↦
    ⟨⟨fun j ↦ if h : w j = i then c ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩ else 0,
      fun j hj ↦ by simp [ne_of_lt hj]⟩,
      funext fun ⟨j, hj⟩ ↦ by simp [proj, (Finset.mem_filter.mp hj).2]⟩
  unfold DecreasingFiltration.hodgeMult
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (proj.quotKerEquivOfSurjective hsurj)).finrank_eq, Module.finrank_pi, Fintype.card_coe]
theorem coordWeightFiltration_isRegular_of_injective (k : Type*) [Field k] {d : ℕ}
    {w : Fin d → ℤ} (hw : Function.Injective w) :
    (coordWeightFiltration k w).IsRegular := fun i ↦ by
  rw [coordWeightFiltration_hodgeMult, Finset.card_le_one]
  exact fun _ ha _ hb ↦ hw ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
theorem coordWeightFiltration_hodgeNumber (k : Type*) [Field k] {d : ℕ} (w : Fin d → ℤ)
    {a b : ℤ} (hw : ∀ j : Fin d, a ≤ w j ∧ w j ≤ b) :
    (coordWeightFiltration k w).hodgeNumber a b = ∑ j : Fin d, w j := by
  unfold DecreasingFiltration.hodgeNumber; simp_rw [coordWeightFiltration_hodgeMult]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d))) (t := Finset.Icc a b)
    (g := w) (f := w) (fun j _ ↦ Finset.mem_Icc.mpr (hw j))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
/-- Explicit matrix-backed **filtered `φ`-module constructor** on `Fin d → R`. -/
@[expose] def mkMatrixFilteredPhiMod (R : Type*) [CommRing R] (p : ℕ) {d : ℕ}
    (w : Fin d → ℤ) (U : Matrix (Fin d) (Fin d) R) (hU : IsUnit U.det) :
    FilteredPhiMod R p (Fin d → R) where
  toDecreasingFiltration := coordWeightFiltration R w
  phi i :=
    { toFun := fun v ↦ U.mulVec fun j ↦
        if i ≤ w j then (p : R) ^ ((w j - i).toNat) * v.1 j else 0
      map_add' := fun _ _ ↦ by
        rw [← Matrix.mulVec_add]; congr 1; funext j; by_cases h : i ≤ w j <;> simp [h, mul_add]
      map_smul' := fun _ _ ↦ by
        rw [← Matrix.mulVec_smul]; congr 1; funext j
        simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
        by_cases h : i ≤ w j; · simp [h]; ring
        · simp [h] }
  phi_compat i v := by
    change U.mulVec _ = (p : R) • U.mulVec _; rw [← Matrix.mulVec_smul]; congr 1; funext j
    by_cases h1 : i + 1 ≤ w j
    · have he : (w j - i).toNat = (w j - (i + 1)).toNat + 1 := by omega
      simp only [h1, show i ≤ w j by omega, ↓reduceIte, Pi.smul_apply, smul_eq_mul, he, pow_succ]
      ring
    · by_cases h2 : i ≤ w j; · simp [h1, h2, v.2 j (by omega)]
      · simp [h1, h2]
  admissible := by
    rw [eq_top_iff]; intro y _; let x := U⁻¹.mulVec y
    have hy : y = ∑ j : Fin d, x j • (U.mulVec (Pi.single (M := fun _ ↦ R) j 1)) := by
      have hmul : U.mulVec x = y := by
        simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
      rw [← hmul]; conv_lhs =>
        rw [show x = ∑ j : Fin d, x j • (Pi.single (M := fun _ ↦ R) j 1) by
          funext r; simp [Finset.sum_apply, Pi.single_apply], Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul U (x j) _
    rw [hy]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j)
      (Submodule.mem_iSup_of_mem (w j) ⟨⟨Pi.single (M := fun _ ↦ R) j 1, fun r hr ↦ by
        simp [show r ≠ j from fun h ↦ by subst h; omega]⟩, ?_⟩)
    change U.mulVec _ = U.mulVec (Pi.single (M := fun _ ↦ R) j 1)
    congr 1; funext r; by_cases hr : r = j <;> simp [hr]
private theorem mkMatrix_inFL {R : Type*} [CommRing R] {p d : ℕ} {w : Fin d → ℤ}
    {U : Matrix (Fin d) (Fin d) R} {hU : IsUnit U.det} (hp : 2 ≤ p)
    (hw : ∀ j : Fin d, 0 ≤ w j ∧ w j ≤ (p : ℤ) - 2) :
    (mkMatrixFilteredPhiMod R p w U hU).InFontaineLaffailleRange p :=
  ((mkMatrixFilteredPhiMod R p w U hU).inFontaineLaffailleRange_iff_hasWeightBounds hp).mpr
    (coordWeightFiltration_hasWeightBounds R w (by omega) hw)
/-- **Concrete Realization 1 (Rank-1 ordinary modules at `p = 5` and `p = 7`)**. -/
theorem rankOne_ordinary_p5_p7_realization :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![1] !![(2 : ZMod 5)] (by decide +revert)
    let M25 := mkMatrixFilteredPhiMod (ZMod (5 ^ 2)) 5 ![1] !![(2 : ZMod 25)] (by decide +revert)
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![2] !![(3 : ZMod 7)] (by decide +revert)
    let L5 : StronglyDivisibleLattice 5 1 :=
      ⟨![1], fun i j _ ↦ by fin_cases i; fin_cases j; rfl, !![(2 : ℤ_[5])], by
        rw [Matrix.det_fin_one]
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))⟩
    let L7 : StronglyDivisibleLattice 7 1 :=
      ⟨![2], fun i j _ ↦ by fin_cases i; fin_cases j; rfl, !![(3 : ℤ_[7])], by
        rw [Matrix.det_fin_one]
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))⟩
    M5.InFontaineLaffailleRange 5 ∧ M25.InFontaineLaffailleRange 5 ∧
      M7.InFontaineLaffailleRange 7 ∧ M5.hodgeMult 1 = 1 ∧ M5.hodgeNumber 0 3 = 1 ∧
      M7.hodgeNumber 0 5 = 2 ∧ L5.frobMatrix.det.valuation = 1 ∧
      L7.frobMatrix.det.valuation = 2 := by
  intro h5 h7 M5 M25 M7 L5 L7
  exact ⟨mkMatrix_inFL (by omega) fun j ↦ by fin_cases j; decide,
    mkMatrix_inFL (by omega) fun j ↦ by fin_cases j; decide,
    mkMatrix_inFL (by omega) fun j ↦ by fin_cases j; decide,
    by rw [show M5.hodgeMult 1 = _ from coordWeightFiltration_hodgeMult (ZMod 5) ![1] 1]; decide,
    by rw [show M5.hodgeNumber 0 3 = _ from
      coordWeightFiltration_hodgeNumber (ZMod 5) ![1] (fun j ↦ by fin_cases j; decide)]; decide,
    by rw [show M7.hodgeNumber 0 5 = _ from
      coordWeightFiltration_hodgeNumber (ZMod 7) ![2] (fun j ↦ by fin_cases j; decide)]; decide,
    by rw [L5.valuation_det_eq_hodgeNumber]; decide,
    by rw [L7.valuation_det_eq_hodgeNumber]; decide⟩
/-- **Concrete Realization 2 (Rank-2 ordinary module at `p = 5` with exact SES additivity)**. -/
theorem rankTwo_ordinary_p5_realization :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0, 1] !![(1 : ZMod 5), 0; 0, 2]
      (by decide +revert)
    let M5s := mkMatrixFilteredPhiMod (ZMod 5) 5 ![1] !![(2 : ZMod 5)] (by decide +revert)
    let M5q := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0] !![(1 : ZMod 5)] (by decide +revert)
    M5.InFontaineLaffailleRange 5 ∧ M5.hodgeNumber 0 3 = 1 ∧
      M5.hodgeNumber 0 3 = M5s.hodgeNumber 0 3 + M5q.hodgeNumber 0 3 ∧
      hodgePolygon ![0, 1] 1 = 0 ∧ hodgePolygon ![0, 1] 2 = 1 := by
  intro h5 M5 M5s M5q
  let ι : FilteredPhiHom M5s M5 := ⟨⟨⟨fun v ↦ ![0, v 0], fun _ _ ↦ by
      funext j; fin_cases j <;> simp⟩, fun _ _ ↦ by funext j; fin_cases j <;> simp⟩,
    fun _ _ ⟨_, hv, h⟩ j hj ↦ by rw [← h]; fin_cases j; · rfl
                                 · exact hv 0 hj,
    fun i ⟨v, _⟩ ↦ by funext j; fin_cases j <;> (by_cases h0 : i ≤ 0 <;> by_cases h1 : i ≤ 1 <;>
      (simp [M5s, M5, mkMatrixFilteredPhiMod, dotProduct, h0, h1]; rfl))⟩
  let π : FilteredPhiHom M5 M5q := ⟨⟨⟨fun v ↦ ![v 0], fun _ _ ↦ by funext j; fin_cases j; rfl⟩,
    fun _ _ ↦ by funext j; fin_cases j; rfl⟩,
    fun _ _ ⟨_, hv, h⟩ j hj ↦ by rw [← h]; fin_cases j; exact hv 0 hj,
    fun i ⟨v, _⟩ ↦ by funext j; fin_cases j; by_cases h0 : i ≤ 0 <;> by_cases h1 : i ≤ 1 <;>
      (simp [M5, M5q, mkMatrixFilteredPhiMod, dotProduct, h0, h1]; rfl)⟩
  have hex : LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap := by
    ext v; exact ⟨fun ⟨_, h⟩ ↦ by rw [← h]; funext j; fin_cases j; rfl,
      fun h ↦ ⟨![v 1], by funext j; fin_cases j; · exact (congrFun h 0).symm
                          · rfl⟩⟩
  refine ⟨mkMatrix_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    by rw [show M5.hodgeNumber 0 3 = _ from coordWeightFiltration_hodgeNumber (ZMod 5) ![0, 1]
      (fun j ↦ by fin_cases j <;> decide)]; decide,
    ι.ses_hodgeNumber_add π (fun _ _ h ↦ by funext j; fin_cases j; exact congrFun h 1)
      (fun v ↦ ⟨![v 0, 0], by funext j; fin_cases j; rfl⟩) hex 0 3, by decide, by decide⟩
/-- **Concrete Realization 3 (Rank-2 supersingular modules at `p = 5, 7`, strict Mazur gap)**. -/
theorem rankTwo_supersingular_p5_p7_realization :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![0, 1] !![(0 : ZMod 7), -1; 1, 0]
      (by decide +revert)
    let L5 : StronglyDivisibleLattice 5 2 :=
      ⟨![0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        !![(0 : ℤ_[5]), -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    M7.InFontaineLaffailleRange 7 ∧ L5.frobMatrix.det.valuation = 1 ∧
      L5.frobMatrix.charpoly.coeff 1 = 0 ∧
      2 * hodgePolygon L5.weights 1 < (L5.frobMatrix.charpoly.coeff 2).valuation +
        (L5.frobMatrix.charpoly.coeff 0).valuation := by
  intro h5 h7 M7 L5
  have htr : L5.frobMatrix.charpoly.coeff 1 = 0 := by
    have ht := Matrix.trace_eq_neg_charpoly_coeff L5.frobMatrix; simp only [Fintype.card_fin] at ht
    rw [show L5.frobMatrix.trace = 0 by
      simp [L5, frobMatrixOf, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]] at ht
    exact neg_eq_zero.mp ht.symm
  have hc0 : L5.frobMatrix.charpoly.coeff 0 = ((5 : ℕ) : ℤ_[5]) := by
    have hd := Matrix.det_eq_sign_charpoly_coeff L5.frobMatrix
    simp only [Fintype.card_fin, even_two, Even.neg_pow, one_pow, one_mul] at hd
    rw [← hd, det_frobMatrixOf, show L5.unitMatrix.det = 1 by simp [L5, Matrix.det_fin_two],
      show hodgePolygon L5.weights 2 = 1 by decide, one_mul, pow_one]
  exact ⟨mkMatrix_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    by rw [L5.valuation_det_eq_hodgeNumber]; decide, htr,
    by rw [hc0, PadicInt.valuation_p, show hodgePolygon L5.weights 1 = 0 by decide]; omega⟩
/-- **Concrete Realization 4 (Rank-3 regular cyclic module at `p = 5, 7` with twist & dual)**. -/
theorem rankThree_regular_p5_p7_realization :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0, 1, 2]
      !![(0 : ZMod 5), 0, 1; 1, 0, 0; 0, 1, 0] (by decide +revert)
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![0, 1, 2]
      !![(1 : ZMod 7), 0, 0; 0, 2, 0; 0, 0, 3] (by decide +revert)
    let L5 : StronglyDivisibleLattice 5 3 :=
      ⟨![0, 1, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        !![(0 : ℤ_[5]), 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩
    M5.InFontaineLaffailleRange 5 ∧ M7.InFontaineLaffailleRange 7 ∧ M5.IsRegular ∧
      M5.hodgeNumber 0 2 = 3 ∧ (M5.twist 1).hodgeNumber 1 3 = 6 ∧
      (M5.twistedDual 2).hodgeNumber 0 2 = 3 ∧ L5.frobMatrix.det.valuation = 3 := by
  intro h5 h7 M5 M7 L5
  have hb5 : M5.HasWeightBounds 0 2 :=
    coordWeightFiltration_hasWeightBounds _ _ (by omega) fun j ↦ by fin_cases j <;> decide
  have htH5 : M5.hodgeNumber 0 2 = 3 := by
    rw [show M5.hodgeNumber 0 2 = _ from coordWeightFiltration_hodgeNumber (ZMod 5) ![0, 1, 2]
      (fun j ↦ by fin_cases j <;> decide)]; decide
  refine ⟨mkMatrix_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    mkMatrix_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    coordWeightFiltration_isRegular_of_injective (ZMod 5) (by decide), htH5, ?_, ?_,
    by rw [L5.valuation_det_eq_hodgeNumber]; decide⟩
  · have h := M5.twist_hodgeNumber hb5 1; simp [htH5] at h; omega
  · have h := M5.twistedDual_hodgeNumber hb5 2; simp [htH5] at h; omega
/-- **Sharp Counterexample 1 (Non-strict filtered map without `φ_i`-compatibility)** at `p = 5`. -/
theorem nonstrict_without_phiCompat_counterexample :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let M0 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0] !![(1 : ZMod 5)] (by decide +revert)
    let M1 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![1] !![(1 : ZMod 5)] (by decide +revert)
    IsFilteredMap M0.toDecreasingFiltration M1.toDecreasingFiltration LinearMap.id ∧
      ¬ IsStrictFilteredMap M0.toDecreasingFiltration M1.toDecreasingFiltration LinearMap.id ∧
      (∀ f : FilteredPhiHom M0 M1, f.toLinearMap ≠ LinearMap.id) := by
  intro h5 M0 M1
  have hns : ¬ IsStrictFilteredMap M0.toDecreasingFiltration M1.toDecreasingFiltration LinearMap.id
      := fun hst ↦ by
    have hm : (![(1 : ZMod 5)] : Fin 1 → ZMod 5) ∈
        LinearMap.range (LinearMap.id : (Fin 1 → ZMod 5) →ₗ[ZMod 5] _) ⊓ M1.fil 1 :=
      ⟨⟨![1], rfl⟩, fun j hj ↦ by fin_cases j; simp at hj⟩
    rw [← hst 1] at hm; obtain ⟨v, hv, hv1⟩ := hm
    exact one_ne_zero (by simpa [hv 0 (by decide)] using (congrFun hv1 0).symm : (1 : ZMod 5) = 0)
  exact ⟨fun i _ ⟨_, hv, h⟩ j hj ↦ by rw [← h]; fin_cases j; exact hv 0 (by dsimp at hj ⊢; omega),
    hns, fun f hf ↦ hns (hf ▸ f.isStrict_field)⟩
/-- **Sharp Counterexample 2 (Weight `p - 1` breaking range & regularity pigeonhole)** (`p=5,7`). -/
theorem weight_pMinusOne_regularity_counterexample :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M4 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![4] !![(1 : ZMod 5)] (by decide +revert)
    ¬ M4.InFontaineLaffailleRange 5 ∧
      (∀ F : DecreasingFiltration (ZMod 5) (Fin 5 → ZMod 5),
        F.InFontaineLaffailleRange 5 → ¬ F.IsRegular) ∧
      (∀ F : DecreasingFiltration (ZMod 7) (Fin 7 → ZMod 7),
        F.InFontaineLaffailleRange 7 → ¬ F.IsRegular) := by
  intro h5 h7 M4
  refine ⟨fun hr ↦ ?_, fun F hr hreg ↦ ?_, fun F hr hreg ↦ ?_⟩
  · have hm : (![(1 : ZMod 5)] : Fin 1 → ZMod 5) ∈ M4.fil 4 := fun j hj ↦ by fin_cases j; simp at hj
    rw [show M4.fil 4 = ⊥ by simpa using hr.2.2, Submodule.mem_bot] at hm
    exact absurd (congrFun hm 0) (by decide)
  · have := F.finrank_le_sub_one_of_regular hr hreg; simp at this
  · have := F.finrank_le_sub_one_of_regular hr hreg; simp at this
/-- **Sharp Counterexample 3 (Non-divisible & non-admissible `φ` violating Mazur inequality)**. -/
theorem nonadmissible_phi_mazur_counterexample :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let w : Fin 2 → ℕ := ![0, 1]
    let U5 : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![(5 : ℤ_[5]), 0; 0, 1]
    ((1 : Matrix (Fin 2) (Fin 2) ℤ_[5]).det.valuation < hodgePolygon w 2) ∧
      ¬ IsUnit U5.det ∧ (frobMatrixOf 5 w U5).det.valuation = 2 ∧
      hodgePolygon w 2 < (frobMatrixOf 5 w U5).det.valuation := by
  intro h5 w U5
  have hw2 : hodgePolygon w 2 = 1 := by decide
  have hd5 : U5.det = ((5 : ℕ) : ℤ_[5]) := by simp [U5, Matrix.det_fin_two]
  have hv5 : (frobMatrixOf 5 w U5).det.valuation = 2 := by
    rw [det_frobMatrixOf, hd5, hw2, pow_one, ← sq, PadicInt.valuation_pow, PadicInt.valuation_p]
  exact ⟨by rw [Matrix.det_one, PadicInt.valuation_one, hw2]; omega,
    by rw [hd5]; exact (PadicInt.irreducible_p (p := 5)).not_isUnit, hv5, by omega⟩
end ConcreteRealizationsSection
end PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
