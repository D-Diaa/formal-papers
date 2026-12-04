module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Submodule.Superfluous

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Relative Superfluity, Completely Irreducible Submodules, and Prime Modules

This module develops foundational module-theoretic notions over semirings and rings:

1. **Relative superfluity** (`Submodule.IsSuperfluousIn`): a submodule $A \le M$ is superfluous in
   a submodule $B \le M$ ($A \ll B$) when $A \le B$ and $A$ is superfluous inside $B$ regarded as an
   $R$-module (`TauCeti.IsSuperfluous (A.comap B.subtype)`). We prove downward and upward
   monotonicity (`IsSuperfluousIn.mono_left`, `IsSuperfluousIn.mono_right`), Leonard's direct
   summand descent lemma (`IsSuperfluousIn.of_isCompl`), semisimple collapse, and the ideal
   Jacobson characterization `Ideal.isSuperfluous_iff_le_ringJacobson`.
2. **Completely irreducible submodules** (`Submodule.IsCompletelyIrreducible`): submodules $N$ that
   cannot be written as a nonempty meet $\inf S$ without already lying in $S$, with indexed `⨅`
   and finite `Fin n` specializations.
3. **Prime modules** (`Module.IsPrime`): nontrivial $R$-modules $M$ (over an arbitrary, not
   necessarily commutative, semiring $R$) in which every nonzero submodule $K \le M$ has the same
   annihilator as $M$, together with concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Submodule.IsSuperfluousIn`, `Submodule.isSuperfluousIn_def`, `Submodule.isSuperfluousIn_iff`,
  `Submodule.isSuperfluousIn_top_iff`, `Submodule.isSuperfluousIn_bot`,
  `Submodule.IsSuperfluousIn.le`, `Submodule.IsSuperfluousIn.isSuperfluous_comap`,
  `Submodule.IsSuperfluousIn.mono_left`, `Submodule.IsSuperfluousIn.mono_right`,
  `Submodule.IsSuperfluousIn.sup`, `Submodule.isSuperfluousIn_sup_iff`,
  `Submodule.IsSuperfluousIn.of_isCompl`, `Submodule.IsSuperfluousIn.eq_bot_of_isSemisimpleModule`,
  `Submodule.isSuperfluousIn_map_equiv_iff`, `Ideal.isSuperfluous_iff_le_ringJacobson`.
- `Submodule.IsCompletelyIrreducible`, `Submodule.isCompletelyIrreducible_def`,
  `Submodule.isCompletelyIrreducible_iff`, `Submodule.IsCompletelyIrreducible.eq_of_iInf`,
  `Submodule.IsCompletelyIrreducible.eq_of_fin_iInf`.
- `Module.IsPrime`, `Module.isPrime_def`, `Module.isPrime_iff`,
  `Module.IsPrime.annihilator_eq_moduleAnnihilator`, `Module.IsPrime.of_linearEquiv`,
  `Module.isPrime_int`, `Module.not_isPrime_zmod_six`.
-/

@[expose] public section

universe u v w

namespace Submodule

section SuperfluousIn

variable {R : Type u} {M : Type v} {M₂ : Type w}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂]

/-- A submodule `A` of `M` is *superfluous in* a submodule `B` of `M` (`A ≪ B`) if `A ≤ B` and
`A.comap B.subtype` is superfluous in `B`. -/
def IsSuperfluousIn (A B : Submodule R M) : Prop :=
  A ≤ B ∧ TauCeti.IsSuperfluous (A.comap B.subtype)

/-- Definitional formula for `Submodule.IsSuperfluousIn`. -/
theorem isSuperfluousIn_def (A B : Submodule R M) :
    IsSuperfluousIn A B ↔ A ≤ B ∧ TauCeti.IsSuperfluous (A.comap B.subtype) :=
  Iff.rfl

/-- Intrinsic characterization of `A ≪ B`: `A ≤ B` and every `C ≤ B` with `A ⊔ C = B` equals
`B`. -/
theorem isSuperfluousIn_iff {A B : Submodule R M} :
    IsSuperfluousIn A B ↔ A ≤ B ∧ ∀ C : Submodule R M, C ≤ B → A ⊔ C = B → C = B := by
  rw [isSuperfluousIn_def, and_congr_right_iff]
  intro hAB
  rw [TauCeti.isSuperfluous_iff]
  constructor
  · intro h C hCB hACB
    have hsup : A.comap B.subtype ⊔ C.comap B.subtype = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : M) ∈ A ⊔ C := hACB ▸ x.2
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr ⟨⟨a, hAB ha⟩, ha, ⟨c, hCB hc⟩, hc, Subtype.ext hac⟩
    have htop := h (C.comap B.subtype) hsup
    refine le_antisymm hCB fun x hx ↦ ?_
    have : (⟨x, hx⟩ : B) ∈ C.comap B.subtype := htop ▸ Submodule.mem_top
    exact this
  · intro h C' hC'
    have hCB : C'.map B.subtype ≤ B := Submodule.map_subtype_le B C'
    have hsup : A ⊔ C'.map B.subtype = B := by
      refine le_antisymm (sup_le hAB hCB) fun x hx ↦ ?_
      have hx' : (⟨x, hx⟩ : B) ∈ A.comap B.subtype ⊔ C' := hC' ▸ Submodule.mem_top
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hx'
      refine Submodule.mem_sup.mpr ⟨a.1, ha, c.1, ⟨c, hc, rfl⟩, congrArg Subtype.val hac⟩
    have heq := h (C'.map B.subtype) hCB hsup
    rw [eq_top_iff]
    intro x _
    have hxB : x.1 ∈ C'.map B.subtype := by rw [heq]; exact x.2
    obtain ⟨c, hc, hcx⟩ := hxB
    exact (Subtype.ext hcx) ▸ hc

/-- If `A.IsSuperfluousIn B`, then `A ≤ B`. -/
theorem IsSuperfluousIn.le {A B : Submodule R M} (h : IsSuperfluousIn A B) : A ≤ B :=
  h.1

/-- If `A.IsSuperfluousIn B`, then `A.comap B.subtype` is superfluous in `B`. -/
theorem IsSuperfluousIn.isSuperfluous_comap {A B : Submodule R M} (h : IsSuperfluousIn A B) :
    TauCeti.IsSuperfluous (A.comap B.subtype) :=
  h.2

/-- Relative superfluity in `⊤` coincides with `TauCeti.IsSuperfluous`. -/
@[simp, grind =]
theorem isSuperfluousIn_top_iff {A : Submodule R M} :
    IsSuperfluousIn A ⊤ ↔ TauCeti.IsSuperfluous A := by
  rw [isSuperfluousIn_iff]
  simp [TauCeti.isSuperfluous_iff]

/-- The zero submodule is superfluous in every submodule `B`. -/
@[simp]
theorem isSuperfluousIn_bot (B : Submodule R M) : IsSuperfluousIn ⊥ B :=
  ⟨bot_le, by simp⟩

/-- Relative superfluity is downward closed in its left argument. -/
theorem IsSuperfluousIn.mono_left {A A' B : Submodule R M}
    (h : IsSuperfluousIn A' B) (hAA' : A ≤ A') : IsSuperfluousIn A B :=
  ⟨hAA'.trans h.1, h.2.mono (Submodule.comap_mono hAA')⟩

/-- Relative superfluity is closed under binary suprema on the left. -/
theorem IsSuperfluousIn.sup {A A' B : Submodule R M}
    (hA : IsSuperfluousIn A B) (hA' : IsSuperfluousIn A' B) : IsSuperfluousIn (A ⊔ A') B := by
  refine ⟨sup_le hA.1 hA'.1, ?_⟩
  have hcomap : (A ⊔ A').comap B.subtype = A.comap B.subtype ⊔ A'.comap B.subtype := by
    ext x
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, a', ha', haa'⟩
      refine ⟨⟨a, hA.1 ha⟩, ha, ⟨a', hA'.1 ha'⟩, ha', Subtype.ext haa'⟩
    · rintro ⟨a, ha, a', ha', haa'⟩
      exact ⟨a.1, ha, a'.1, ha', congrArg Subtype.val haa'⟩
  rw [hcomap]
  exact hA.2.sup hA'.2

/-- `A ⊔ A' ≪ B` if and only if both `A ≪ B` and `A' ≪ B`. -/
@[simp]
theorem isSuperfluousIn_sup_iff {A A' B : Submodule R M} :
    IsSuperfluousIn (A ⊔ A') B ↔ IsSuperfluousIn A B ∧ IsSuperfluousIn A' B :=
  ⟨fun h ↦ ⟨h.mono_left le_sup_left, h.mono_left le_sup_right⟩, fun h ↦ h.1.sup h.2⟩

/-- Transport along a linear equivalence preserves and reflects relative superfluity. -/
@[simp]
theorem isSuperfluousIn_map_equiv_iff (e : M ≃ₗ[R] M₂) {A B : Submodule R M} :
    IsSuperfluousIn (A.map (e : M →ₗ[R] M₂)) (B.map (e : M →ₗ[R] M₂)) ↔ IsSuperfluousIn A B := by
  rw [isSuperfluousIn_iff, isSuperfluousIn_iff]
  constructor
  · rintro ⟨hAB, h⟩
    refine ⟨(Submodule.map_le_map_iff_of_injective e.injective _ _).mp hAB, fun C hCB hACB ↦ ?_⟩
    have heq := h (C.map (e : M →ₗ[R] M₂)) (Submodule.map_mono hCB)
      (by rw [← Submodule.map_sup, hACB])
    exact Submodule.map_injective_of_injective e.injective heq
  · rintro ⟨hAB, h⟩
    refine ⟨Submodule.map_mono hAB, fun C hCB hACB ↦ ?_⟩
    have hCeq : (C.comap (e : M →ₗ[R] M₂)).map (e : M →ₗ[R] M₂) = C :=
      Submodule.map_comap_eq_of_surjective e.surjective C
    have hCsub : C.comap (e : M →ₗ[R] M₂) ≤ B := fun x hx ↦ by
      have : e x ∈ B.map (e : M →ₗ[R] M₂) := hCB hx
      rcases this with ⟨y, hy, hyx⟩
      rwa [← e.injective hyx]
    have hsup : A ⊔ C.comap (e : M →ₗ[R] M₂) = B := by
      refine Submodule.map_injective_of_injective e.injective ?_
      rw [Submodule.map_sup, hCeq, hACB]
    rw [← hCeq, h _ hCsub hsup]

end SuperfluousIn

section SuperfluousInRing

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Relative superfluity is upward closed in its ambient submodule: if `A ≪ B` and `B ≤ C`, then
`A ≪ C`. -/
theorem IsSuperfluousIn.mono_right {A B C : Submodule R M}
    (h : IsSuperfluousIn A B) (hBC : B ≤ C) : IsSuperfluousIn A C := by
  rw [isSuperfluousIn_iff] at h ⊢
  refine ⟨h.1.trans hBC, fun L hLC hALC ↦ ?_⟩
  have hLB : L ⊓ B ≤ B := inf_le_right
  have hsup : A ⊔ (L ⊓ B) = B := by
    refine le_antisymm (sup_le h.1 hLB) fun b hb ↦ ?_
    have hbAL : b ∈ A ⊔ L := hALC ▸ hBC hb
    obtain ⟨a, ha, l, hl, hal⟩ := Submodule.mem_sup.mp hbAL
    have hlB : l ∈ B := by
      have heq : l = b - a := (sub_eq_of_eq_add' hal.symm).symm
      rw [heq]
      exact B.sub_mem hb (h.1 ha)
    exact Submodule.mem_sup.mpr ⟨a, ha, l, ⟨hl, hlB⟩, hal⟩
  have heq : L ⊓ B = B := h.2 (L ⊓ B) hLB hsup
  have hBL : B ≤ L := (le_inf_iff.mp heq.symm.le).1
  exact le_antisymm hLC (hALC ▸ sup_le (h.1.trans hBL) le_rfl)

/-- **Leonard's lemma**: if `S ≤ E ≤ F`, `S ≪ F`, and `E` is a direct summand of `F`, then
`S ≪ E`. -/
theorem IsSuperfluousIn.of_isCompl {S E F : Submodule R M}
    (hSE : S ≤ E) (hEF : E ≤ F) (hSF : IsSuperfluousIn S F)
    (hcomp : ∃ C : Submodule R M, C ≤ F ∧ Disjoint E C ∧ E ⊔ C = F) :
    IsSuperfluousIn S E := by
  obtain ⟨C, hCF, hEC_disj, hEC⟩ := hcomp
  rw [isSuperfluousIn_iff] at hSF ⊢
  refine ⟨hSE, fun L hLE hSL ↦ ?_⟩
  have hLCF : L ⊔ C ≤ F := sup_le (hLE.trans hEF) hCF
  have hsupF : S ⊔ (L ⊔ C) = F := by
    rw [← sup_assoc, hSL, hEC]
  have hLCE : L ⊔ C = F := hSF.2 (L ⊔ C) hLCF hsupF
  refine le_antisymm hLE fun e he ↦ ?_
  have heF : e ∈ L ⊔ C := hLCE ▸ hEF he
  obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.mp heF
  have hcE : c ∈ E := by
    have heq : c = e - l := (sub_eq_of_eq_add' hlc.symm).symm
    rw [heq]
    exact E.sub_mem he (hLE hl)
  have hc0 : c = 0 := (Submodule.disjoint_def.mp hEC_disj) c hcE hc
  have hel : e = l := by rw [← hlc, hc0, add_zero]
  exact hel ▸ hl

end SuperfluousInRing

section SuperfluousInSemisimple

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- In a semisimple module `M`, the only submodule superfluous in `B` is `⊥`. -/
theorem IsSuperfluousIn.eq_bot_of_isSemisimpleModule [IsSemisimpleModule R M]
    {A B : Submodule R M} (h : IsSuperfluousIn A B) : A = ⊥ := by
  have : IsSemisimpleModule R B := inferInstance
  let p : Submodule R B := A.comap B.subtype
  obtain ⟨C', hC'⟩ := ComplementedLattice.exists_isCompl p
  have htop := h.2.eq_top_of_sup_eq_top hC'.sup_eq_top
  have hbot : p = ⊥ := by
    simpa only [htop, inf_top_eq] using hC'.inf_eq_bot
  exact eq_bot_iff.mpr fun x hx ↦ by
    have : (⟨x, h.1 hx⟩ : B) ∈ p := hx
    rw [hbot] at this
    simpa using congrArg Subtype.val ((Submodule.mem_bot R).mp this)

end SuperfluousInSemisimple

end Submodule

namespace Ideal

section SuperfluousIdeal

variable {R : Type u} [Ring R]

/-- An ideal `I : Ideal R` is superfluous in `R` if and only if `I ≤ Ring.jacobson R`. -/
theorem isSuperfluous_iff_le_ringJacobson {I : Ideal R} :
    TauCeti.IsSuperfluous I ↔ I ≤ Ring.jacobson R := by
  rw [TauCeti.isSuperfluous_iff_le_jacobson]

end SuperfluousIdeal

end Ideal

namespace Submodule

/-! ### Completely Irreducible Submodules -/

section CompletelyIrreducible

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `N` of `M` is *completely irreducible* if whenever `N = sInf S` for a nonempty set
`S` of submodules of `M`, we already have `N ∈ S`. -/
def IsCompletelyIrreducible (N : Submodule R M) : Prop :=
  ∀ S : Set (Submodule R M), S.Nonempty → N = sInf S → N ∈ S

/-- Definitional formula for `Submodule.IsCompletelyIrreducible`. -/
theorem isCompletelyIrreducible_def (N : Submodule R M) :
    IsCompletelyIrreducible N ↔ ∀ S : Set (Submodule R M), S.Nonempty → N = sInf S → N ∈ S :=
  Iff.rfl

/-- Equivalent characterization of `Submodule.IsCompletelyIrreducible`. -/
theorem isCompletelyIrreducible_iff {N : Submodule R M} :
    IsCompletelyIrreducible N ↔ ∀ S : Set (Submodule R M), S.Nonempty → N = sInf S → N ∈ S :=
  Iff.rfl

/-- A completely irreducible submodule written as a nonempty indexed infimum `⨅ i, f i` equals
`f i` for some index `i`. -/
theorem IsCompletelyIrreducible.eq_of_iInf {N : Submodule R M} (hN : IsCompletelyIrreducible N)
    {ι : Type*} [Nonempty ι] (f : ι → Submodule R M) (hf : N = ⨅ i, f i) :
    ∃ i : ι, N = f i := by
  have hmem : N ∈ Set.range f := hN (Set.range f) (Set.range_nonempty f) (by simpa [sInf_range])
  rcases hmem with ⟨i, hi⟩
  exact ⟨i, hi.symm⟩

/-- Finite `Fin n` specialization of `Submodule.IsCompletelyIrreducible.eq_of_iInf` for `n > 0`. -/
theorem IsCompletelyIrreducible.eq_of_fin_iInf {N : Submodule R M} (hN : IsCompletelyIrreducible N)
    {n : ℕ} (hn : 0 < n) (f : Fin n → Submodule R M) (hf : N = ⨅ i, f i) :
    ∃ i : Fin n, N = f i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hN.eq_of_iInf f hf

end CompletelyIrreducible

end Submodule

/-! ### Prime Modules -/

namespace Module

section PrimeModule

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` is a *prime module* if `M` is nontrivial and every nonzero submodule `K ≤ M`
has the same annihilator ideal as `M`: `K.annihilator = Module.annihilator R M`. -/
class IsPrime : Prop where
  nontrivial : Nontrivial M
  annihilator_eq : ∀ K : Submodule R M, K ≠ ⊥ → K.annihilator = Module.annihilator R M

attribute [instance] IsPrime.nontrivial

variable {R M}

/-- Definitional characterization of `Module.IsPrime`. -/
theorem isPrime_def :
    IsPrime R M ↔
      Nontrivial M ∧ ∀ K : Submodule R M, K ≠ ⊥ → K.annihilator = Module.annihilator R M :=
  ⟨fun h ↦ ⟨h.nontrivial, h.annihilator_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Equivalence characterization of `Module.IsPrime`. -/
theorem isPrime_iff :
    IsPrime R M ↔
      Nontrivial M ∧ ∀ K : Submodule R M, K ≠ ⊥ → K.annihilator = Module.annihilator R M :=
  isPrime_def

/-- In a prime module `M`, every nonzero submodule has annihilator equal to
`Module.annihilator R M`. -/
theorem IsPrime.annihilator_eq_moduleAnnihilator [IsPrime R M]
    {K : Submodule R M} (hK : K ≠ ⊥) : K.annihilator = Module.annihilator R M :=
  IsPrime.annihilator_eq K hK

/-- Linear equivalences preserve `Module.IsPrime`. -/
theorem IsPrime.of_linearEquiv {M₂ : Type w} [AddCommMonoid M₂] [Module R M₂]
    [IsPrime R M] (e : M ≃ₗ[R] M₂) : IsPrime R M₂ := by
  refine ⟨e.injective.nontrivial, fun K hK ↦ ?_⟩
  have hK' : K.comap (e : M →ₗ[R] M₂) ≠ ⊥ := fun heq ↦ hK <| by
    rw [← Submodule.map_comap_eq_of_surjective e.surjective K, heq, Submodule.map_bot]
  have h1 : K.annihilator = (K.comap (e : M →ₗ[R] M₂)).annihilator := by
    ext r
    rw [Submodule.mem_annihilator, Submodule.mem_annihilator]
    refine ⟨fun h x hx ↦ e.injective ?_, fun h y hy ↦ ?_⟩
    · have := h (e x) hx
      rw [← map_smul] at this
      simpa using this
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_smul, h x hy, map_zero]
  have h2 : Module.annihilator R M₂ = Module.annihilator R M := by
    ext r
    simp only [Module.mem_annihilator]
    exact ⟨fun h x ↦ e.injective (by simpa [← map_smul] using h (e x)),
      fun h y ↦ by obtain ⟨x, rfl⟩ := e.surjective y; rw [← map_smul, h x, map_zero]⟩
  rw [h1, h2]
  exact IsPrime.annihilator_eq _ hK'

/-- Positive `[Nontrivial]` witness: `ℤ` as a `ℤ`-module is a faithful prime module. -/
theorem isPrime_int : IsPrime ℤ ℤ where
  nontrivial := inferInstance
  annihilator_eq K hK := by
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    ext r
    rw [Submodule.mem_annihilator, Module.mem_annihilator]
    refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
    have hrk : r • k = 0 := h k hkK
    rcases mul_eq_zero.mp hrk with rfl | rfl
    · simp
    · exact absurd rfl hk0

/-- Negative `[Nontrivial]` witness: `ZMod 6` as a `ℤ`-module is not a prime module. -/
theorem not_isPrime_zmod_six : ¬ IsPrime ℤ (ZMod 6) := by
  intro h
  have hK : Submodule.span ℤ {(2 : ZMod 6)} ≠ ⊥ := fun heq ↦ by
    have : (2 : ZMod 6) = 0 :=
      (Submodule.mem_bot ℤ).mp (heq ▸ Submodule.mem_span_singleton_self _)
    revert this; decide
  have heq := h.annihilator_eq _ hK
  have h3mem : (3 : ℤ) ∈ (Submodule.span ℤ {(2 : ZMod 6)}).annihilator := by
    rw [Submodule.mem_annihilator]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_smul, zsmul_eq_mul]
    push_cast
    have h6 : (3 : ZMod 6) * 2 = 0 := by decide
    calc
      ((3 : ZMod 6) * (c : ZMod 6)) * 2 = (c : ZMod 6) * (3 * 2) := by ring
      _ = (c : ZMod 6) * 0 := by rw [h6]
      _ = 0 := by ring
  have h3ann : (3 : ℤ) ∈ Module.annihilator ℤ (ZMod 6) := heq ▸ h3mem
  have h3one := (Module.mem_annihilator.mp h3ann) (1 : ZMod 6)
  revert h3one; decide

end PrimeModule

end Module
