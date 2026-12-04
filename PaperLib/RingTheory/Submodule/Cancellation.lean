module

public import PaperLib.RingTheory.Submodule.Multiplication
public import PaperLib.RingTheory.Submodule.Superfluous

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Cancellation Modules and El-Bast–Smith Theorems for Multiplication Modules

Building on `PaperLib.RingTheory.Submodule.Multiplication` (`Module.IsMultiplication`) and
`PaperLib.RingTheory.Submodule.Superfluous` (`Module.IsPrime`), this module develops
cancellation modules and El-Bast–Smith's structural theorems over commutative semirings and rings:

1. **Cancellation modules** (`Module.IsCancellation`): `R`-modules `M` for which
   `I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)` implies `I = J` for all ideals `I, J`.
2. **El-Bast–Smith direct summand annihilator theorem**
   (`Submodule.annihilator_sup_eq_top_of_isCompl_of_isMultiplication`): if `M = N ⊕ K` is a
   multiplication module with `N, K` finitely generated, then `N.annihilator ⊔ K.annihilator = ⊤`.
3. **El-Bast–Smith cancellation theorem**: every finitely generated faithful multiplication module
   over a commutative ring satisfies `I • ⊤ ≤ J • ⊤ → I ≤ J`
   (`Module.IsMultiplication.le_of_smul_top_le_of_finite_of_faithfulSMul`) and is therefore a
   cancellation module (`Module.IsMultiplication.isCancellation_of_finite_of_faithfulSMul`).
4. **Domain prime-module theorem**: every nontrivial faithful multiplication module over an
   integral domain is a prime module
   (`Module.IsPrime.of_isMultiplication_of_faithfulSMul_of_isDomain`).

## Main declarations

- `Module.IsCancellation`, `Module.isCancellation_def`, `Module.isCancellation_iff`.
- `Submodule.annihilator_sup_eq_top_of_isCompl_of_isMultiplication`.
- `Module.IsMultiplication.le_of_smul_top_le_of_finite_of_faithfulSMul`,
  `Module.IsMultiplication.isCancellation_of_finite_of_faithfulSMul`.
- `Module.IsPrime.of_isMultiplication_of_faithfulSMul_of_isDomain`.
- `Module.isCancellation_int`, `Module.not_isCancellation_zmod_two`.
-/

public section

universe u v

namespace Module

section Cancellation

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` over a commutative semiring `R` is a *cancellation module* if
`I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)` implies `I = J` for all ideals `I, J`. -/
class IsCancellation : Prop where
  eq_of_smul_top_eq : ∀ I J : Ideal R,
    I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) → I = J

variable {R M}

/-- Definitional characterization of `Module.IsCancellation`. -/
theorem isCancellation_def :
    IsCancellation R M ↔
      ∀ I J : Ideal R, I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) → I = J :=
  ⟨fun h ↦ h.eq_of_smul_top_eq, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Module.IsCancellation`. -/
theorem isCancellation_iff :
    IsCancellation R M ↔
      ∀ I J : Ideal R, I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) → I = J :=
  isCancellation_def

end Cancellation

end Module

namespace Submodule

section ElBastSmithDirectSum

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- **El-Bast–Smith direct summand annihilator theorem**: if `M = N ⊕ K` is a multiplication module
with `N` and `K` finitely generated submodules, then `N.annihilator ⊔ K.annihilator = ⊤`. -/
theorem annihilator_sup_eq_top_of_isCompl_of_isMultiplication
    [Module.IsMultiplication R M] {N K : Submodule R M} (hNK : IsCompl N K)
    (hN : N.FG) (hK : K.FG) :
    N.annihilator ⊔ K.annihilator = ⊤ := by
  have hMfg : (⊤ : Submodule R M).FG := by
    rw [← hNK.sup_eq_top]
    exact hN.sup hK
  let I := N.colon Set.univ
  let J := K.colon Set.univ
  have hNI : N = I • (⊤ : Submodule R M) := (Submodule.colon_univ_smul_top_eq N).symm
  have hKJ : K = J • (⊤ : Submodule R M) := (Submodule.colon_univ_smul_top_eq K).symm
  have hIK : I ≤ K.annihilator := by
    intro r hr
    rw [Submodule.mem_annihilator]
    intro k hk
    have hrk : r • k ∈ N := (Submodule.mem_colon_univ_iff.mp hr) k
    have hrk' : r • k ∈ K := K.smul_mem r hk
    exact (Submodule.disjoint_def.mp hNK.disjoint) (r • k) hrk hrk'
  have hJN : J ≤ N.annihilator := by
    intro r hr
    rw [Submodule.mem_annihilator]
    intro n hn
    have hrn : r • n ∈ K := (Submodule.mem_colon_univ_iff.mp hr) n
    have hrn' : r • n ∈ N := N.smul_mem r hn
    exact (Submodule.disjoint_def.mp hNK.disjoint) (r • n) hrn' hrn
  have hIJtop : (I ⊔ J) • (⊤ : Submodule R M) = ⊤ := by
    rw [Submodule.sup_smul, ← hNI, ← hKJ, hNK.sup_eq_top]
  obtain ⟨r, hrIJ, hrsmul⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (I ⊔ J) (⊤ : Submodule R M) hMfg hIJtop.symm.le
  have h1r_annM : 1 - r ∈ Module.annihilator R M := by
    rw [Module.mem_annihilator]
    intro x
    rw [sub_smul, one_smul, hrsmul x Submodule.mem_top, sub_self]
  have h1r_N : 1 - r ∈ N.annihilator := by
    rw [Submodule.mem_annihilator]
    intro n _
    exact (Module.mem_annihilator.mp h1r_annM) n
  have hr_sup : r ∈ N.annihilator ⊔ K.annihilator :=
    sup_le (hIK.trans le_sup_right) (hJN.trans le_sup_left) hrIJ
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : R) ∈ N.annihilator ⊔ K.annihilator := by
    have hadd : (1 - r) + r = 1 := sub_add_cancel 1 r
    rw [← hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1r_N) hr_sup
  simpa using Ideal.mul_mem_left _ x h1

end ElBastSmithDirectSum

end Submodule

namespace Module

section ElBastSmith

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- **El-Bast–Smith monotonicity**: in a finitely generated faithful multiplication module `M` over
a commutative ring `R`, `I • ⊤ ≤ J • ⊤` implies `I ≤ J`. -/
theorem IsMultiplication.le_of_smul_top_le_of_finite_of_faithfulSMul
    [Module.Finite R M] [FaithfulSMul R M] [IsMultiplication R M]
    {I J : Ideal R} (hIJ : I • (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M)) : I ≤ J := by
  intro a haI
  let K : Ideal R := J.colon {a}
  by_contra haJ
  have hKtop : K ≠ ⊤ := fun htop ↦ haJ <| by
    have h1 : (1 : R) ∈ K := htop ▸ Submodule.mem_top
    simpa [K, Submodule.mem_colon_singleton] using h1
  obtain ⟨m, hmMax, hKm⟩ := Ideal.exists_le_maximal K hKtop
  by_cases hmM : m • (⊤ : Submodule R M) = ⊤
  · obtain ⟨u, hum, husmul⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
      m (⊤ : Submodule R M) Module.Finite.fg_top hmM.symm.le
    have hu1 : (1 - u : R) = 0 := eq_of_smul_eq_smul (α := M) fun y ↦ by
      rw [sub_smul, one_smul, husmul y Submodule.mem_top, sub_self, zero_smul]
    have h1m : (1 : R) ∈ m := by
      have : u = 1 := (sub_eq_zero.mp hu1).symm
      exact this ▸ hum
    exact hmMax.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  · have hex : ∃ x : M, x ∉ m • (⊤ : Submodule R M) := by
      by_contra hnot
      push Not at hnot
      exact hmM (top_unique fun x _ ↦ hnot x)
    obtain ⟨x, hx⟩ := hex
    obtain ⟨A, hA⟩ := IsMultiplication.exists_ideal_smul_top (R := R) (M := M)
      (Submodule.span R {x})
    have hAm : ¬ A ≤ m := fun hle ↦ hx <| by
      have hxA : x ∈ A • (⊤ : Submodule R M) := hA ▸ Submodule.mem_span_singleton_self x
      exact Submodule.smul_mono_left hle hxA
    have hsup : A ⊔ m = ⊤ := (Ideal.isMaximal_def.mp hmMax).2 _
      (lt_of_le_of_ne le_sup_right fun heq ↦ hAm (heq ▸ le_sup_left))
    have h1 : (1 : R) ∈ A ⊔ m := hsup ▸ Submodule.mem_top
    obtain ⟨s, hsA, u, hum, hsu⟩ := Submodule.mem_sup.mp h1
    have hsm : s ∉ m := fun hsm ↦ hmMax.ne_top ((Ideal.eq_top_iff_one m).mpr <| by
      rw [← hsu]; exact m.add_mem hsm hum)
    have hs_span : ∀ y : M, ∃ r : R, r • x = s • y := fun y ↦ by
      have hy : s • y ∈ Submodule.span R {x} :=
        hA ▸ Submodule.smul_mem_smul hsA Submodule.mem_top
      exact Submodule.mem_span_singleton.mp hy
    have hax : a • x ∈ J • (⊤ : Submodule R M) :=
      hIJ (Submodule.smul_mem_smul haI Submodule.mem_top)
    have hsax : ∃ j' ∈ J, s • (a • x) = j' • x := by
      refine Submodule.smul_induction_on hax (fun r hr y _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
      · obtain ⟨t, ht⟩ := hs_span y
        refine ⟨r * t, J.mul_mem_right t hr, ?_⟩
        rw [smul_comm s r y, ← ht, mul_smul]
      · obtain ⟨j₁, hj₁, h1'⟩ := hz₁
        obtain ⟨j₂, hj₂, h2'⟩ := hz₂
        exact ⟨j₁ + j₂, J.add_mem hj₁ hj₂, by rw [smul_add, h1', h2', add_smul]⟩
    obtain ⟨j', hj'J, hj'eq⟩ := hsax
    have hbs : s * (s * a - j') = 0 := eq_of_smul_eq_smul (α := M) fun y ↦ by
      obtain ⟨r, hr⟩ := hs_span y
      have hbx : (s * a - j') • x = 0 := by
        rw [sub_smul, mul_smul, hj'eq, sub_self]
      rw [mul_comm s (s * a - j'), mul_smul, ← hr, smul_comm, hbx, smul_zero, zero_smul]
    have hs2a : s ^ 2 * a ∈ J := by
      have heq : s ^ 2 * a = s * j' := by
        calc
          s ^ 2 * a = s * (s * a - j') + s * j' := by ring
          _ = 0 + s * j' := by rw [hbs]
          _ = s * j' := zero_add _
      rw [heq]
      exact J.mul_mem_left s hj'J
    have hs2m : s ^ 2 ∈ m := hKm (Submodule.mem_colon_singleton.mpr hs2a)
    exact hsm (hmMax.isPrime.mem_of_pow_mem 2 hs2m)

/-- **El-Bast–Smith cancellation theorem**: every finitely generated faithful multiplication module
over a commutative ring is a cancellation module. -/
theorem IsMultiplication.isCancellation_of_finite_of_faithfulSMul
    [Module.Finite R M] [FaithfulSMul R M] [IsMultiplication R M] :
    IsCancellation R M :=
  ⟨fun _ _ hIJ ↦ le_antisymm
    (IsMultiplication.le_of_smul_top_le_of_finite_of_faithfulSMul hIJ.le)
    (IsMultiplication.le_of_smul_top_le_of_finite_of_faithfulSMul hIJ.symm.le)⟩

end ElBastSmith

section DomainPrime

/-- Every nontrivial faithful multiplication module over an integral domain is a prime module. -/
theorem IsPrime.of_isMultiplication_of_faithfulSMul_of_isDomain
    {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Nontrivial M] [FaithfulSMul R M] [IsMultiplication R M] :
    IsPrime R M := by
  refine ⟨inferInstance, fun K hK ↦ ?_⟩
  obtain ⟨I, hI⟩ := IsMultiplication.exists_ideal_smul_top (R := R) (M := M) K
  have hIne : I ≠ ⊥ := fun hI0 ↦ hK (by rw [hI, hI0, Submodule.bot_smul])
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  ext r
  rw [Submodule.mem_annihilator, Module.mem_annihilator]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  have hra0 : r * a = 0 := eq_of_smul_eq_smul (α := M) fun y ↦ by
    have hay : a • y ∈ K := hI ▸ Submodule.smul_mem_smul haI Submodule.mem_top
    rw [mul_smul, zero_smul]; exact h (a • y) hay
  rcases mul_eq_zero.mp hra0 with rfl | rfl
  · exact zero_smul R x
  · exact absurd rfl ha0

end DomainPrime

section Examples

/-- `ℤ` is a cancellation `ℤ`-module. -/
theorem isCancellation_int : IsCancellation ℤ ℤ :=
  IsMultiplication.isCancellation_of_finite_of_faithfulSMul

/-- `ZMod 2` as a `ℤ`-module is not a cancellation module. -/
theorem not_isCancellation_zmod_two : ¬ IsCancellation ℤ (ZMod 2) := by
  intro h
  have h2top : (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ZMod 2)) =
      (⊥ : Ideal ℤ) • (⊤ : Submodule ℤ (ZMod 2)) := by
    rw [Submodule.bot_smul, eq_bot_iff, Submodule.smul_le]
    rintro r hr x _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [Submodule.mem_bot, zsmul_eq_mul]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_mul]
  have heq : (Ideal.span {(2 : ℤ)} : Ideal ℤ) = ⊥ := h.eq_of_smul_top_eq _ _ h2top
  have h2mem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.subset_span rfl
  exact absurd ((Submodule.mem_bot ℤ).mp h2mem) (by norm_num)

end Examples

end Module
