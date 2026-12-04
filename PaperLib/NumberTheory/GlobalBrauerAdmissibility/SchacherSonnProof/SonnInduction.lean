module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.Perm.FinFour.Matching

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CentralTwoCovers
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicQuarticKummer
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.GroupStructure
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.HomocyclicLayer
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.OddCoprimeRealization
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.QuarticKummerRealization
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SexticQuarticKummer
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SplitCyclicBase
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.TwoThreeDecoupling
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.TwoThreeStructure
import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Inductive Assembly of Sonn's Rational Admissibility Theorem

This module assembles the strong-induction and $\{2, 3\}$-group realization spine of J. Sonn's
theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983),
411–419), proving `IsBrauerAdmissibleGroup ℚ G` unconditionally under standard Lean axioms for
every finite
solvable Sylow-metacyclic group `G : Type u` by combining:

1. **Odd metacyclic coprime semidirect realization** (`exists_odd_metacyclic_coprime_realization`);
2. **Homocyclic $2$-group by metacyclic $3$-group realization**
   (`exists_homocyclic_rankTwo_realization` over `exists_metacyclic_pGroup_realization`);
3. **Sextic-to-quartic Kummer realization** $S_3 \to S_4$ (`exists_quartic_kummer_over_s3`).

Specifically:
- `exists_two_three_realization_of_steps` dispatches all five structural cases of
  `two_three_sylowMetacyclic_cases` (2-groups, $P_3 \rtimes P_2$, $(\mathbb{Z}/2^k\mathbb{Z})^2
  \rtimes P_3$, $A_4$-cover fiber products over $C_3$, and $S_4$/$S_4$-cover fiber products over
  $S_3$) using `exists_metacyclic_pGroup_realization`, `exists_quartic_kummer_over_c3`,
  `exists_central_two_cover_over_a4`, `exists_real_quadratic_base`,
  `exists_epsilon_of_central_two_cover_perm_fin_four`, `exists_central_two_cover_over_s4`, and
  coprime Galois fiber-product composita (`galSupEquivFiberProd`).
- `exists_sonn_realization_of_steps` performs strong induction on `Nat.card G`: whenever a prime
  $p \ge 5$ divides $|G|$, `exists_normal_sylow_of_largest_prime_ge_five` splits off the normal
  Sylow $p$-subgroup for the largest prime divisor $p \ge 5$ as $G \cong P \rtimes K$, realizing
  $K$ inductively (unramified at $p$) and lifting by `h_odd_semidirect`.
- `isBrauerAdmissibleGroup_rat_of_steps` and
  `isBrauerAdmissibleGroup_rat_of_sylow_metacyclic` transport the resulting `Type 0` realization to
  any universe `Type u` via `isBrauerAdmissibleGroup_of_hasDoubleSylowPlaces` and
  `isBrauerAdmissibleGroup_rat_of_type_zero`.

## Main declarations (in `TauCeti.Algebra.SchacherSonnProof`)

- `exists_two_three_realization_of_steps`
- `exists_sonn_realization_of_steps`
- `isBrauerAdmissibleGroup_rat_of_steps`
- `isBrauerAdmissibleGroup_rat_of_sylow_metacyclic` :
  unconditional proof under standard Lean axioms of Sonn's theorem.
-/

public section

open IntermediateField IsDedekindDomain Module
open scoped NumberField AdicCompletionExtension Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

universe u

/-! ### 1. Group-Theoretic and Galois Fiber-Product Helpers -/

private lemma exists_ne_one_of_card_two {H : Type*} [Group H] (h : Nat.card H = 2) :
    ∃ x : H, x ≠ 1 := by
  by_contra! hall
  have : Subsingleton H := ⟨fun a b ↦ by rw [hall a, hall b]⟩
  have := Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨1⟩⟩
  omega

private noncomputable def mulEquivOfCardTwo {H₁ H₂ : Type*} [Group H₁] [Finite H₁]
    [Group H₂] [Finite H₂] (h₁ : Nat.card H₁ = 2) (h₂ : Nat.card H₂ = 2) : H₁ ≃* H₂ := by
  classical
  let _ := Fintype.ofFinite H₁; let _ := Fintype.ofFinite H₂
  let x : H₁ := (exists_ne_one_of_card_two h₁).choose
  have hx1 : x ≠ 1 := (exists_ne_one_of_card_two h₁).choose_spec
  let y : H₂ := (exists_ne_one_of_card_two h₂).choose
  have hy1 : y ≠ 1 := (exists_ne_one_of_card_two h₂).choose_spec
  have hx2 : x ^ 2 = 1 := by rw [← h₁, Nat.card_eq_fintype_card]; exact pow_card_eq_one (x := x)
  have hy2 : y ^ 2 = 1 := by rw [← h₂, Nat.card_eq_fintype_card]; exact pow_card_eq_one (x := y)
  have hall₁ : ∀ a : H₁, a = 1 ∨ a = x := fun a ↦
    eq_one_or_eq_of_card_two_sq_eq_one (H := ⊤) (by rwa [Subgroup.card_top])
      (Subgroup.mem_top x) hx1 hx2 a (Subgroup.mem_top a)
  have hall₂ : ∀ b : H₂, b = 1 ∨ b = y := fun b ↦
    eq_one_or_eq_of_card_two_sq_eq_one (H := ⊤) (by rwa [Subgroup.card_top])
      (Subgroup.mem_top y) hy1 hy2 b (Subgroup.mem_top b)
  refine
    { toFun := fun a ↦ if a = 1 then 1 else y
      invFun := fun b ↦ if b = 1 then 1 else x
      left_inv := fun a ↦ by rcases hall₁ a with rfl | rfl <;> simp [hx1, hy1]
      right_inv := fun b ↦ by rcases hall₂ b with rfl | rfl <;> simp [hx1, hy1]
      map_mul' := fun a b ↦ by
        have hxmul : x * x = 1 := by simpa [sq] using hx2
        have hymul : y * y = 1 := by simpa [sq] using hy2
        rcases hall₁ a with rfl | rfl <;> rcases hall₁ b with rfl | rfl <;>
          simp [hx1, hxmul, hymul] }

private lemma restrictNormalHom_inclusion_trans
    {F K L : IntermediateField ℚ (SeparableClosure ℚ)} [Normal ℚ F] [Normal ℚ K]
    (hFK : F ≤ K) (hKL : K ≤ L) (σ : L ≃ₐ[ℚ] L) :
    (IntermediateField.inclusion (hFK.trans hKL)).restrictNormalHom σ =
      (IntermediateField.inclusion hFK).restrictNormalHom
        ((IntermediateField.inclusion hKL).restrictNormalHom σ) := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  have hinc : ∀ y : F, IntermediateField.inclusion (hFK.trans hKL) y =
      IntermediateField.inclusion hKL (IntermediateField.inclusion hFK y) := fun _ ↦ rfl
  rw [hinc, hinc]
  have h1 := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hKL) σ
    (IntermediateField.inclusion hFK x)
  have h2 := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hFK)
    ((IntermediateField.inclusion hKL).restrictNormalHom σ) x
  exact ((congrArg (IntermediateField.inclusion hKL) h2).trans h1).symm

private lemma le_of_restrictNormalHom_ker_le
    {E K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [IsGalois ℚ L] [Normal ℚ E] [Normal ℚ K]
    (hEL : E ≤ L) (hKL : K ≤ L)
    (hker : ∀ σ : L ≃ₐ[ℚ] L,
      (IntermediateField.inclusion hKL).restrictNormalHom σ = 1 →
      (IntermediateField.inclusion hEL).restrictNormalHom σ = 1) :
    E ≤ K := by
  have hfix : (K.restrict hKL).fixingSubgroup ≤ (E.restrict hEL).fixingSubgroup := by
    intro σ hσ
    have hK1 : (IntermediateField.inclusion hKL).restrictNormalHom σ = 1 := by
      rw [AlgHom.restrictNormalHom_eq_iff]
      intro x
      exact hσ ⟨⟨x.1, hKL x.2⟩, (IntermediateField.mem_restrict hKL _).mpr x.2⟩
    have hE1 : (IntermediateField.inclusion hEL).restrictNormalHom σ = 1 := hker σ hK1
    rintro ⟨y, hy⟩
    have hyE : y.1 ∈ E := (IntermediateField.mem_restrict hEL y).mp hy
    have hcomm := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hEL) σ ⟨y.1, hyE⟩
    rw [hE1, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  have hle_sub : E.restrict hEL ≤ K.restrict hKL := by
    rw [← IntermediateField.fixedField_fixingSubgroup (E.restrict hEL),
      ← IntermediateField.fixedField_fixingSubgroup (K.restrict hKL)]
    exact IntermediateField.fixedField_antitone hfix
  intro x hx
  exact (IntermediateField.mem_restrict hKL ⟨x, hEL hx⟩).mp
    (hle_sub ((IntermediateField.mem_restrict hEL ⟨x, hEL hx⟩).mpr hx))

private lemma exists_aut_alternatingGroupFour_comp_eq
    (π₄₃ : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3))
    (hπ_ker : π₄₃.ker =
      TauCeti.symmetricGroupFourMatchingHom.ker.subgroupOf (alternatingGroup (Fin 4))) :
    ∃ c : alternatingGroup (Fin 4) ≃* alternatingGroup (Fin 4),
      ∀ x : alternatingGroup (Fin 4),
        π₄₃ (c x) = TauCeti.alternatingGroupFourZModThreeHom x := by
  let f := TauCeti.alternatingGroupFourZModThreeHom
  have hker_eq : π₄₃.ker = f.ker :=
    hπ_ker.trans ker_alternatingGroupFourZModThreeHom_eq_subgroupOf.symm
  obtain ⟨g₀, hg₀⟩ := TauCeti.alternatingGroupFourZModThreeHom_surjective (Multiplicative.ofAdd 1)
  have hg₀_ne : f g₀ ≠ 1 := by rw [hg₀]; decide
  have hzmod3_dich : ∀ a : Multiplicative (ZMod 3),
      a = 1 ∨ a = Multiplicative.ofAdd 1 ∨ a = (Multiplicative.ofAdd 1)⁻¹ := by decide
  have hagree : ∀ (h : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3)),
      h.ker = f.ker → h g₀ = f g₀ → ∀ x, h x = f x := by
    intro h hhker hhg₀ x
    rcases hzmod3_dich (f x) with h0 | h1 | h2
    · have hmem : x ∈ f.ker := h0
      exact (MonoidHom.mem_ker.mp (hhker.symm ▸ hmem)).trans h0.symm
    · have hmem : g₀⁻¹ * x ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hg₀, h1, inv_mul_cancel]
      have hh1 : h (g₀⁻¹ * x) = 1 := MonoidHom.mem_ker.mp (hhker.symm ▸ hmem)
      rw [map_mul, map_inv, inv_mul_eq_one, hhg₀] at hh1
      rw [← hh1, hg₀, h1]
    · have hmem : g₀ * x ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, hg₀, h2, mul_inv_cancel]
      have hh1 : h (g₀ * x) = 1 := MonoidHom.mem_ker.mp (hhker.symm ▸ hmem)
      rw [map_mul, hhg₀, hg₀] at hh1
      rw [h2]
      exact eq_inv_of_mul_eq_one_right hh1
  have hπg₀_ne : π₄₃ g₀ ≠ 1 := fun h1 ↦ hg₀_ne (MonoidHom.mem_ker.mp (hker_eq ▸ h1))
  have hzmod3_cases : ∀ a b : Multiplicative (ZMod 3), a ≠ 1 → b ≠ 1 → a = b ∨ a = b⁻¹ := by
    decide
  rcases hzmod3_cases (π₄₃ g₀) (f g₀) hπg₀_ne hg₀_ne with heq | hinv
  · exact ⟨MulEquiv.refl _, hagree π₄₃ hker_eq heq⟩
  · let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hs_sq : s * s = 1 := Equiv.swap_mul_self 0 1
    have hconj_mem : ∀ x : alternatingGroup (Fin 4),
        s * x.1 * s ∈ alternatingGroup (Fin 4) := fun x ↦ by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul,
        Equiv.Perm.mem_alternatingGroup.mp x.2, mul_one, ← map_mul, hs_sq, map_one]
    have hinv_calc : ∀ x : alternatingGroup (Fin 4), s * (s * x.1 * s) * s = x.1 := fun x ↦ by
      calc s * (s * x.1 * s) * s = (s * s) * x.1 * (s * s) := by group
        _ = x.1 := by rw [hs_sq, one_mul, mul_one]
    let c : alternatingGroup (Fin 4) ≃* alternatingGroup (Fin 4) :=
      { toFun := fun x ↦ ⟨s * x.1 * s, hconj_mem x⟩
        invFun := fun x ↦ ⟨s * x.1 * s, hconj_mem x⟩
        left_inv := fun x ↦ Subtype.ext (hinv_calc x)
        right_inv := fun x ↦ Subtype.ext (hinv_calc x)
        map_mul' := fun x y ↦ Subtype.ext (by
          calc s * (x.1 * y.1) * s = s * x.1 * (s * s) * y.1 * s := by rw [hs_sq, mul_one]; group
            _ = (s * x.1 * s) * (s * y.1 * s) := by group) }
    have hcker : (π₄₃.comp c.toMonoidHom).ker = f.ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        ← MonoidHom.mem_ker, hker_eq, ker_alternatingGroupFourZModThreeHom_eq_subgroupOf,
        Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, MonoidHom.mem_ker]
      change TauCeti.symmetricGroupFourMatchingHom (s * x.1 * s) = 1 ↔ _
      rw [map_mul, map_mul]
      have hms : TauCeti.symmetricGroupFourMatchingHom s *
          TauCeti.symmetricGroupFourMatchingHom s = 1 := by rw [← map_mul, hs_sq, map_one]
      constructor
      · intro h1
        have h1' : TauCeti.symmetricGroupFourMatchingHom s *
            TauCeti.symmetricGroupFourMatchingHom x.1 *
            TauCeti.symmetricGroupFourMatchingHom s = 1 := h1
        calc TauCeti.symmetricGroupFourMatchingHom x.1
            = TauCeti.symmetricGroupFourMatchingHom s *
                (TauCeti.symmetricGroupFourMatchingHom s *
                  TauCeti.symmetricGroupFourMatchingHom x.1 *
                  TauCeti.symmetricGroupFourMatchingHom s) *
                TauCeti.symmetricGroupFourMatchingHom s := by
              simp only [mul_assoc, hms, mul_one]; rw [← mul_assoc, hms, one_mul]
          _ = 1 := by rw [h1', mul_one, hms]
      · intro h1; rw [h1, mul_one, hms]
    have hs3_conj : ∀ τ σ : Equiv.Perm (Fin 3),
        τ ^ 2 = 1 → τ ≠ 1 → σ ^ 3 = 1 → σ ≠ 1 → τ * σ * τ = σ⁻¹ := by decide
    have hτ_sq : TauCeti.symmetricGroupFourMatchingHom s ^ 2 = 1 := by
      rw [sq, ← map_mul, hs_sq, map_one]
    have hτ_ne : TauCeti.symmetricGroupFourMatchingHom s ≠ 1 := fun h1 ↦ by
      have hs_v4 : s ∈ TauCeti.symmetricGroupFourMatchingHom.ker := h1
      rw [TauCeti.ker_symmetricGroupFourMatchingHom] at hs_v4
      rcases Subgroup.mem_map.mp hs_v4 with ⟨y, -, hy⟩
      have hs_even : s ∈ alternatingGroup (Fin 4) := hy ▸ y.2
      have hs_sign : Equiv.Perm.sign s = 1 := Equiv.Perm.mem_alternatingGroup.mp hs_even
      have hs_odd : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)
      rw [hs_odd] at hs_sign; exact absurd hs_sign (by decide)
    have hσ_ne : TauCeti.symmetricGroupFourMatchingHom g₀.1 ≠ 1 := fun h1 ↦ by
      have hmem : g₀ ∈ f.ker := by
        rw [ker_alternatingGroupFourZModThreeHom_eq_subgroupOf, Subgroup.mem_subgroupOf]
        exact h1
      exact hg₀_ne hmem
    have hσ_cube : TauCeti.symmetricGroupFourMatchingHom g₀.1 ^ 3 = 1 := by
      have hg3 : g₀ ^ 3 ∈ f.ker := by rw [MonoidHom.mem_ker, map_pow, hg₀]; decide
      rw [ker_alternatingGroupFourZModThreeHom_eq_subgroupOf, Subgroup.mem_subgroupOf,
        MonoidHom.mem_ker] at hg3
      simpa [map_pow] using hg3
    have hprod_ker : g₀ * c g₀ ∈ f.ker := by
      rw [ker_alternatingGroupFourZModThreeHom_eq_subgroupOf, Subgroup.mem_subgroupOf,
        MonoidHom.mem_ker]
      change TauCeti.symmetricGroupFourMatchingHom (g₀.1 * (s * g₀.1 * s)) = 1
      rw [map_mul, map_mul, map_mul,
        hs3_conj _ _ hτ_sq hτ_ne hσ_cube hσ_ne, mul_inv_cancel]
    have hcg₀_eq : (π₄₃.comp c.toMonoidHom) g₀ = f g₀ := by
      have h1 : π₄₃ (g₀ * c g₀) = 1 := MonoidHom.mem_ker.mp (hker_eq.symm ▸ hprod_ker)
      rw [map_mul] at h1
      change π₄₃ (c g₀) = f g₀
      rw [eq_inv_of_mul_eq_one_right h1, hinv, inv_inv]
    exact ⟨c, hagree (π₄₃.comp c.toMonoidHom) hcker hcg₀_eq⟩

private lemma fiberProd_compositum_realization
    {G Q R C : Type} [Group G] [Group Q] [Group R] [Group C]
    (π_Q : Q →* C) (π_R : R →* C)
    (eG : G ≃* (π_Q.comp (MonoidHom.fst Q R)).eqLocus (π_R.comp (MonoidHom.snd Q R)))
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (B : Finset ℕ)
    {F L_Q L_R : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [FiniteDimensional ℚ L_Q] [IsGalois ℚ L_Q]
    [FiniteDimensional ℚ L_R] [IsGalois ℚ L_R]
    (hFQ : F ≤ L_Q) (hFR : F ≤ L_R)
    (e_F : (F ≃ₐ[ℚ] F) ≃* C) (e_Q : Q ≃* (L_Q ≃ₐ[ℚ] L_Q)) (e_R : R ≃* (L_R ≃ₐ[ℚ] L_R))
    (hcompat_Q : ∀ q : Q, π_Q q = e_F ((IntermediateField.inclusion hFQ).restrictNormalHom (e_Q q)))
    (hcompat_R : ∀ r : R, π_R r = e_F ((IntermediateField.inclusion hFR).restrictNormalHom (e_R r)))
    (hcop : Nat.Coprime (Module.finrank ℚ L_Q / Module.finrank ℚ F)
      (Module.finrank ℚ L_R / Module.finrank ℚ F))
    (hcop2 : Nat.Coprime (Module.finrank ℚ L_R / Module.finrank ℚ F) 2)
    (hcop3 : Nat.Coprime (Module.finrank ℚ L_Q / Module.finrank ℚ F) 3)
    (hQ_double2 : HasDoubleSylowPlace L_Q 2) (hR_double3 : HasDoubleSylowPlace L_R 3)
    (hQ_real : IsTotallyReal L_Q) (hR_real : IsTotallyReal L_R)
    (hQ_unr : ∀ r ∈ B, IsUnramifiedAtPrime L_Q r)
    (hR_unr : ∀ r ∈ B, IsUnramifiedAtPrime L_R r) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (_ : G ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  have hinf : L_Q ⊓ L_R = F := inf_eq_of_coprime_finrank hFQ hFR hcop
  let L : IntermediateField ℚ (SeparableClosure ℚ) := L_Q ⊔ L_R
  have _ : FiniteDimensional ℚ L := finiteDimensional_sup L_Q L_R
  have _ : IsGalois ℚ L := isGalois_sup L_Q L_R
  let prodEq : (Q × R) ≃* ((L_Q ≃ₐ[ℚ] L_Q) × (L_R ≃ₐ[ℚ] L_R)) := MulEquiv.prodCongr e_Q e_R
  let fpQR := (π_Q.comp (MonoidHom.fst Q R)).eqLocus (π_R.comp (MonoidHom.snd Q R))
  have hmap : fpQR.map prodEq.toMonoidHom = galFiberProdSubgroup hFQ hFR := by
    ext ⟨σ, τ⟩
    rw [Subgroup.mem_map, mem_galFiberProdSubgroup_iff]
    constructor
    · rintro ⟨⟨q, r⟩, hqr, hpair⟩
      have hσ : e_Q q = σ := congrArg Prod.fst hpair
      have hτ : e_R r = τ := congrArg Prod.snd hpair
      apply e_F.injective
      rw [← hσ, ← hτ, ← hcompat_Q q, ← hcompat_R r]
      exact hqr
    · intro hστ
      refine ⟨(e_Q.symm σ, e_R.symm τ), ?_,
        Prod.ext (e_Q.apply_symm_apply σ) (e_R.apply_symm_apply τ)⟩
      change π_Q (e_Q.symm σ) = π_R (e_R.symm τ)
      rw [hcompat_Q, hcompat_R, e_Q.apply_symm_apply, e_R.apply_symm_apply, hστ]
  let eFP : fpQR ≃* galFiberProdSubgroup hFQ hFR :=
    (fpQR.equivMapOfInjective prodEq.toMonoidHom prodEq.injective).trans
      (MulEquiv.subgroupCongr hmap)
  let eL : G ≃* (L ≃ₐ[ℚ] L) := (eG.trans eFP).trans (galSupEquivFiberProd hFQ hFR hinf).symm
  have hfin_prod := finrank_sup_mul_finrank_eq_of_inf_eq hFQ hFR hinf
  have hdvd_FQ : Module.finrank ℚ F ∣ Module.finrank ℚ L_Q :=
    IntermediateField.finrank_dvd_of_le_right hFQ
  have hdvd_FR : Module.finrank ℚ F ∣ Module.finrank ℚ L_R :=
    IntermediateField.finrank_dvd_of_le_right hFR
  have hposF : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hfin_eq_Q : Module.finrank ℚ L =
      Module.finrank ℚ L_Q * (Module.finrank ℚ L_R / Module.finrank ℚ F) :=
    Nat.eq_of_mul_eq_mul_right hposF <| by
      calc Module.finrank ℚ L * Module.finrank ℚ F
          = Module.finrank ℚ L_Q * Module.finrank ℚ L_R := hfin_prod
        _ = Module.finrank ℚ L_Q * (Module.finrank ℚ L_R / Module.finrank ℚ F) *
              Module.finrank ℚ F := by rw [mul_assoc, Nat.div_mul_cancel hdvd_FR]
  have hfin_eq_R : Module.finrank ℚ L =
      Module.finrank ℚ L_R * (Module.finrank ℚ L_Q / Module.finrank ℚ F) :=
    Nat.eq_of_mul_eq_mul_right hposF <| by
      calc Module.finrank ℚ L * Module.finrank ℚ F
          = Module.finrank ℚ L_Q * Module.finrank ℚ L_R := hfin_prod
        _ = Module.finrank ℚ L_R * (Module.finrank ℚ L_Q / Module.finrank ℚ F) *
              Module.finrank ℚ F := by
            rw [mul_comm (finrank ℚ L_Q), mul_assoc, Nat.div_mul_cancel hdvd_FQ]
  have hdiv_Q_ne : Module.finrank ℚ L_Q / Module.finrank ℚ F ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd_FQ) hposF).ne'
  have hdiv_R_ne : Module.finrank ℚ L_R / Module.finrank ℚ F ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd_FR) hposF).ne'
  have hfac2 : (Module.finrank ℚ L_Q).factorization 2 = (Module.finrank ℚ L).factorization 2 := by
    rw [hfin_eq_Q, Nat.factorization_mul Module.finrank_pos.ne' hdiv_R_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm),
      add_zero]
  have hfac3 : (Module.finrank ℚ L_R).factorization 3 = (Module.finrank ℚ L).factorization 3 := by
    rw [hfin_eq_R, Nat.factorization_mul Module.finrank_pos.ne' hdiv_Q_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp hcop3.symm),
      add_zero]
  have hdouble : HasDoubleSylowPlaces L := by
    rw [hasDoubleSylowPlaces_iff]
    intro p hp hpL
    have hpG : p ∣ Nat.card G := by
      rwa [Nat.card_congr eL.toEquiv, IsGalois.card_aut_eq_finrank ℚ L]
    rcases h23 p hp hpG with rfl | rfl
    · exact hasDoubleSylowPlace_sup_left hQ_double2 hfac2
    · exact hasDoubleSylowPlace_sup_right hR_double3 hfac3
  exact ⟨L, inferInstance, inferInstance, eL, hdouble, isTotallyReal_sup hQ_real hR_real,
    fun r hrB ↦ isUnramifiedAtPrime_sup (hQ_unr r hrB) (hR_unr r hrB)⟩

private lemma k6_other_ramification_three_of_quadratic_base
    {ℓ₁ ℓ₂ : ℕ}
    (E₂ K₆ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E₂]
    [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    (hE₂K₆ : E₂ ≤ K₆)
    (hE₂_deg : Module.finrank ℚ E₂ = 2)
    (hK₆_deg : Module.finrank ℚ K₆ = 6)
    (hE₂_unr : ∀ p : ℕ, p.Prime → p ≠ ℓ₁ → p ≠ ℓ₂ → IsUnramifiedAtPrime E₂ p)
    (p : ℕ) (hp : p.Prime) (h1 : p ≠ ℓ₁) (h2 : p ≠ ℓ₂) :
    IsUnramifiedAtPrime K₆ p ∨
      (let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
       ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
         w.asIdeal.ramificationIdx ℤ = 3) := by
  by_cases hunr : IsUnramifiedAtPrime K₆ p
  · exact Or.inl hunr
  · right
    let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
    let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
    let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
    have _ : IsScalarTower ℚ E₂ K₆ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower ℤ (𝓞 E₂) (𝓞 K₆) :=
      IsScalarTower.of_algebraMap_eq fun n ↦ NumberField.RingOfIntegers.ext (by simp)
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 E₂) (𝓞 K₆) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
    have _ : IsGalois E₂ K₆ := IsGalois.tower_top_of_isGalois ℚ E₂ K₆
    have _ : Module.Free ℚ E₂ := Module.Free.of_divisionRing ℚ E₂
    have _ : Module.Free E₂ K₆ := Module.Free.of_divisionRing E₂ K₆
    have hdeg_E₂K₆ : Module.finrank E₂ K₆ = 3 := by
      have hm : Module.finrank ℚ E₂ * Module.finrank E₂ K₆ = Module.finrank ℚ K₆ :=
        Module.finrank_mul_finrank ℚ E₂ K₆
      rw [hE₂_deg, hK₆_deg] at hm
      omega
    have hE₂_p : _root_.Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(p : ℤ)}) :=
      (isUnramifiedAtPrime_iff E₂ p).mp (hE₂_unr p hp h1 h2)
    intro w hw_over
    have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp w.asIdeal).mpr hw_over
    let u : HeightOneSpectrum (𝓞 E₂) := w.under (𝓞 E₂)
    have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
    have _ : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
      change Ideal.span {(p : ℤ)} = (w.asIdeal.under (𝓞 E₂)).under ℤ
      rw [Ideal.under_under]
      exact Ideal.LiesOver.over (P := w.asIdeal) (p := Ideal.span {(p : ℤ)})⟩
    have he_u : u.asIdeal.ramificationIdx ℤ = 1 :=
      _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hE₂_p ‹_›
    have he_tower : w.asIdeal.ramificationIdx ℤ = w.asIdeal.ramificationIdx (𝓞 E₂) := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) u.asIdeal w.asIdeal, he_u, one_mul]
    have hdvd3 : w.asIdeal.ramificationIdx (𝓞 E₂) ∣ 3 := by
      have hcard_stab : Nat.card (MulAction.stabilizer (K₆ ≃ₐ[E₂] K₆) w.asIdeal) ∣ 3 := by
        rw [← hdeg_E₂K₆, ← IsGalois.card_aut_eq_finrank E₂ K₆]
        exact Subgroup.card_subgroup_dvd_card _
      rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 E₂) w.asIdeal]
        at hcard_stab
      exact (dvd_mul_right _ _).trans hcard_stab
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1_ram | h3_ram
    · exfalso
      apply hunr
      rw [isUnramifiedAtPrime_iff]
      dsimp only
      intro Q hQ hQ_over
      have _ : Q.IsPrime := hQ
      have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_over
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := K₆ ≃ₐ[ℚ] K₆)
        (Ideal.span {(p : ℤ)}) w.asIdeal Q
      have heQ : Q.ramificationIdx ℤ = 1 := by
        rw [← hσ, Ideal.ramificationIdx_smul, he_tower, h1_ram]
      exact Ideal.ramificationIdx_eq_one_iff.mp heQ
    · rw [he_tower, h3_ram]

private lemma splitsCompletely_descend_tower
    {E₂ K₆ L_R : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E₂] [FiniteDimensional ℚ K₆] [FiniteDimensional ℚ L_R]
    (hE₂K₆ : E₂ ≤ K₆) (hK₆L_R : K₆ ≤ L_R)
    {p : ℕ} (hp : p.Prime)
    (hsplit_top :
      let _ : _root_.Algebra E₂ L_R := (IntermediateField.inclusion (hE₂K₆.trans hK₆L_R)).toAlgebra
      let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
      let _ : NumberField L_R := NumberField.of_module_finite ℚ L_R
      ∀ (w' : HeightOneSpectrum (𝓞 L_R)) [w'.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 E₂) = 1) :
    let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
    let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
    let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
    ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
      w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1 := by
  intro _ _ _ w hw_over
  let _ : _root_.Algebra K₆ L_R := (IntermediateField.inclusion hK₆L_R).toAlgebra
  let _ : _root_.Algebra E₂ L_R := (IntermediateField.inclusion (hE₂K₆.trans hK₆L_R)).toAlgebra
  let _ : NumberField L_R := NumberField.of_module_finite ℚ L_R
  have _ : IsScalarTower (𝓞 E₂) (𝓞 K₆) (𝓞 L_R) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K₆) (𝓞 L_R) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  obtain ⟨w', hw'⟩ := HeightOneSpectrum.under_surjective (𝓞 K₆) (𝓞 L_R) w
  have _ : w'.asIdeal.LiesOver w.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw'.symm⟩
  have _ : w'.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal :=
    Ideal.LiesOver.trans w'.asIdeal w.asIdeal (ratPrimePlace p hp).asIdeal
  obtain ⟨he1, hf1⟩ := hsplit_top w'
  rw [Ideal.ramificationIdx_tower (R := 𝓞 E₂) w.asIdeal w'.asIdeal,
    Ideal.inertiaDeg_tower (R := 𝓞 E₂) w.asIdeal w'.asIdeal] at *
  exact ⟨Nat.eq_one_of_mul_eq_one_right he1, Nat.eq_one_of_mul_eq_one_right hf1⟩

private lemma hasDoubleSylowPlace_two_of_s4_ell
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4))
    (hK₄_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 4 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8) :
    HasDoubleSylowPlace K₄ 2 := by
  rw [hasDoubleSylowPlace_iff]
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  have hfin24 : Module.finrank ℚ K₄ = 24 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K₄, Nat.card_congr e₄.toEquiv, Nat.card_perm]; norm_num
  have hfac2 : (Module.finrank ℚ K₄).factorization 2 = 3 := by
    rw [hfin24, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
  refine ⟨ratPrimePlace ℓ₁ hℓ₁, ratPrimePlace ℓ₂ hℓ₂,
    fun h ↦ hℓ_ne (by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hg),
    fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
  · rw [hfac2, (hK₄_ell ℓ₁ (by simp) hℓ₁ w₁).2]; norm_num
  · rw [hfac2, (hK₄_ell ℓ₂ (by simp) hℓ₂ w₂).2]; norm_num

/-! ### 2. Branch 4 (`A₄`-Cover over `C₃`) Helper -/

private lemma realize_branch4_a4_cover
    {G E R : Type} [Group G] [Group E] [Finite E] [Group R] [Finite R]
    [Group.IsMetacyclic R]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (α : E →* alternatingGroup (Fin 4)) (π_R : R →* Multiplicative (ZMod 3))
    (hα_surj : Function.Surjective α) (hα_card : Nat.card α.ker = 2)
    (hα_cent : α.ker ≤ Subgroup.center E) (hα_frat : ∀ H : Subgroup E, H.map α = ⊤ → H = ⊤)
    (hE_q8 : ∀ S₂ : Sylow 2 E, Nonempty (S₂ ≃* QuaternionGroup 2))
    (hR_3 : IsPGroup 3 R) (hπ_R_surj : Function.Surjective π_R)
    (eG : G ≃* ((TauCeti.alternatingGroupFourZModThreeHom.comp α).comp (MonoidHom.fst E R)).eqLocus
      (π_R.comp (MonoidHom.snd E R))) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : G ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  classical
  obtain ⟨L_R, hfinLR, hgalLR, e_R, hLR_double, hLR_real, hLR_unr⟩ :=
    exists_metacyclic_pGroup_realization Nat.prime_three R hR_3 (insert 2 (insert 3 B))
  have _ := hfinLR; have _ := hgalLR
  have h3_dvd_LR : 3 ∣ Module.finrank ℚ L_R := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L_R, ← Nat.card_congr e_R.toEquiv,
      Subgroup.card_eq_card_quotient_mul_card_subgroup π_R.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π_R hπ_R_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact dvd_mul_right 3 _
  have hLR_double3 : HasDoubleSylowPlace L_R 3 :=
    (hasDoubleSylowPlaces_iff L_R).mp hLR_double 3 Nat.prime_three h3_dvd_LR
  obtain ⟨K₃, hK₃LR, hfinK₃, hgalK₃, e_K₃, he_K₃_compat, _, hK₃_unr, hK₃_real⟩ :=
    exists_subfield_of_surjective e_R π_R hπ_R_surj
  have _ := hfinK₃; have _ := hgalK₃
  let e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3) := e_K₃.symm
  have hcompat_R : ∀ r : R,
      π_R r = e₃ ((IntermediateField.inclusion hK₃LR).restrictNormalHom (e_R r)) := fun r ↦ by
    rw [← he_K₃_compat r, e_K₃.symm_apply_apply]
  obtain ⟨ℓ₁, ℓ₂, q_aux, K₄, hK₃K₄, hfinK₄, hgalK₄, e₄, π₄₃, _, hπ₄₃_ker,
    ⟨hℓ₁, hℓ₂, hℓ_ne, hℓ₁_gt, hℓ₂_gt, _, _, hℓ₁_mod, hℓ₂_mod⟩,
    ⟨hq_aux, _⟩, hK₄_real, he₄_compat, ⟨hK₄_2, hK₄_3, hK₄_B⟩, hK₄_other, hK₄_ell⟩ :=
    exists_quartic_kummer_over_c3 B hB_prime hB_odd K₃ (hK₃_real hLR_real) e₃
      (hK₃_unr 2 (hLR_unr 2 (by simp))) (hK₃_unr 3 (hLR_unr 3 (by simp)))
      (fun p hp ↦ hK₃_unr p (hLR_unr p (by simp [hp])))
  have _ := hfinK₄; have _ := hgalK₄
  obtain ⟨c, hc_eq⟩ := exists_aut_alternatingGroupFour_comp_eq π₄₃ hπ₄₃_ker
  let α' : E →* alternatingGroup (Fin 4) := c.toMonoidHom.comp α
  have hα'_ker : α'.ker = α.ker := by ext x; simp [α']
  have hα'_frat : ∀ H : Subgroup E, H.map α' = ⊤ → H = ⊤ := fun H hH ↦ by
    apply hα_frat H
    have hmap : (H.map α).map c.toMonoidHom = ⊤ := by rwa [← Subgroup.map_map] at hH
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨z, hz, hcz⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top (c y))
    exact c.injective hcz ▸ hz
  obtain ⟨L_E, hK₄LE, hfinLE, hgalLE, eE, hLE_real, hLE_compat, hLE_unrB, hLE_double2⟩ :=
    exists_central_two_cover_over_a4 α' (c.surjective.comp hα_surj) (hα'_ker ▸ hα_card)
      (hα'_ker ▸ hα_cent) hα'_frat hE_q8 B hB_prime hB_odd ℓ₁ ℓ₂ q_aux hℓ₁ hℓ₂ hℓ_ne hℓ₁_gt hℓ₂_gt
      hℓ₁_mod hℓ₂_mod hq_aux K₄ hK₄_real e₄ hK₄_2 hK₄_3 hK₄_B
      (fun p hp _ _ h1 h2 hq ↦ (hK₄_other p hp h1 h2 hq).imp_right fun h ↦ h.2.2)
      (fun p hp_mem hp ↦ by
        dsimp only; intro w _; exact ⟨(hK₄_ell p hp_mem hp w).1, (hK₄_ell p hp_mem hp w).2.2⟩)
  have _ := hfinLE; have _ := hgalLE
  have hK₃LE : K₃ ≤ L_E := hK₃K₄.trans hK₄LE
  have hcompat_E : ∀ x : E,
      (TauCeti.alternatingGroupFourZModThreeHom.comp α) x =
        e₃ ((IntermediateField.inclusion hK₃LE).restrictNormalHom (eE.symm x)) := fun x ↦ by
    rw [restrictNormalHom_inclusion_trans hK₃K₄ hK₄LE, ← he₄_compat, ← hLE_compat,
      eE.apply_symm_apply]
    exact (hc_eq (α x)).symm
  have hfinK₃_eq : Module.finrank ℚ K₃ = 3 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K₃, Nat.card_congr e₃.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfinLE_eq : Module.finrank ℚ L_E = 24 := by
    have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      have h := (alternatingGroup (Fin 4)).index_mul_card
      have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm]; norm_num
      rw [alternatingGroup.index_eq_two (α := Fin 4), h24] at h; omega
    rw [← IsGalois.card_aut_eq_finrank ℚ L_E, Nat.card_congr eE.toEquiv,
      Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hα_surj).toEquiv,
      hcardA4, hα_card]
  have hdiv_LE : Module.finrank ℚ L_E / Module.finrank ℚ K₃ = 8 := by rw [hfinLE_eq, hfinK₃_eq]
  have hdiv_LR_pow : ∃ m : ℕ, Module.finrank ℚ L_R / Module.finrank ℚ K₃ = 3 ^ m := by
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hR_3
    have hfinLR_eq : Module.finrank ℚ L_R = 3 ^ k := by
      rw [← IsGalois.card_aut_eq_finrank ℚ L_R, ← Nat.card_congr e_R.toEquiv, hk]
    rcases k with _ | m
    · exfalso; rw [hfinLR_eq, pow_zero] at h3_dvd_LR; omega
    · exact ⟨m, by rw [hfinLR_eq, hfinK₃_eq, pow_succ, Nat.mul_div_cancel _ (by decide)]⟩
  obtain ⟨m, hm⟩ := hdiv_LR_pow
  exact fiberProd_compositum_realization
    (TauCeti.alternatingGroupFourZModThreeHom.comp α) π_R eG h23 B hK₃LE hK₃LR e₃ eE.symm e_R
    hcompat_E hcompat_R
    (by rw [hdiv_LE, hm]; exact (by decide : Nat.Coprime 8 3).pow_right m)
    (by rw [hm]; exact (by decide : Nat.Coprime 3 2).pow_left m)
    (by rw [hdiv_LE]; decide)
    hLE_double2 hLR_double3 hLE_real hLR_real hLE_unrB (fun r hrB ↦ hLR_unr r (by simp [hrB]))

/-! ### 3. Step Hypotheses, Branch 5 (`S₄`/Cover over `S₃`), `{2, 3}`-Realization, and Induction -/

section SonnSteps

variable
  (h_odd_semidirect :
    ∀ {p : ℕ}, p.Prime → 3 ≤ p →
      ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → [Group.IsMetacyclic P] →
      ∀ (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K],
        IsTotallyReal K → Nat.Coprime (Module.finrank ℚ K) p → IsUnramifiedAtPrime K p →
      ∀ (φ : (K ≃ₐ[ℚ] K) →* MulAut P) (B : Finset ℕ),
        ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
          (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
          (e : P ⋊[φ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)),
          IsTotallyReal L ∧
          (∀ (x : P) (σ : K ≃ₐ[ℚ] K),
            (IntermediateField.inclusion hKL).restrictNormalHom (e ⟨x, σ⟩) = σ) ∧
          (let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
           let _ : NumberField K := NumberField.of_module_finite ℚ K
           let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
           ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
             ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
               w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
          (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
          HasDoubleSylowPlace L p ∧
          (HasDoubleSylowPlaces K → HasDoubleSylowPlaces L))
  (h_two_three_homo :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (P₃ : Type) [Group P₃] [Finite P₃] [Group.IsMetacyclic P₃], IsPGroup 3 P₃ →
      ∀ (φ : P₃ →* MulAut (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)))) (B : Finset ℕ),
        ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
          (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
          (_ : Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) ⋊[φ] P₃ ≃* (L ≃ₐ[ℚ] L)),
          HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r)
  (h_s3_to_s4 :
    ∀ (B : Finset ℕ), (∀ p ∈ B, p.Prime) → (∀ p ∈ B, p ≠ 2) →
      ∀ (ℓ₁ ℓ₂ : ℕ), ℓ₁.Prime → ℓ₂.Prime → ℓ₁ ≠ ℓ₂ →
        3 < ℓ₁ → 3 < ℓ₂ → ℓ₁ ∉ B → ℓ₂ ∉ B → ℓ₁ % 4 = 3 → ℓ₂ % 4 = 3 →
      ∀ (E₂ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E₂],
        Module.finrank ℚ E₂ = 2 →
        (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
          let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
          ∀ (w : HeightOneSpectrum (𝓞 E₂)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
            w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1) →
      ∀ (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
        (hE₂K₆ : E₂ ≤ K₆), IsTotallyReal K₆ →
      ∀ (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3)),
        IsUnramifiedAtPrime K₆ 2 → IsUnramifiedAtPrime K₆ 3 →
        (∀ p ∈ B, IsUnramifiedAtPrime K₆ p) →
        (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
          let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
          let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
          let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
          ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
            w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1) →
        (∀ (p : ℕ) (hp : p.Prime),
          p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ →
            IsUnramifiedAtPrime K₆ p ∨
            (let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
             ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
               w.asIdeal.ramificationIdx ℤ = 3)) →
        ∃ (q_aux : ℕ) (_ : q_aux.Prime)
          (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (hK₆K₄ : K₆ ≤ K₄)
          (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄)
          (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4)),
          q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∧
          IsTotallyReal K₄ ∧
          (∀ σ : K₄ ≃ₐ[ℚ] K₄,
            TauCeti.symmetricGroupFourMatchingHom (e₄ σ) =
              e₆ ((IntermediateField.inclusion hK₆K₄).restrictNormalHom σ)) ∧
          (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
            (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
          (∀ (p : ℕ) (hp : p.Prime),
            p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
              IsUnramifiedAtPrime K₄ p ∨
              (let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
               ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
                 w.asIdeal.ramificationIdx ℤ = 3)) ∧
          (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
            let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
            ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
              w.asIdeal.ramificationIdx ℤ = 4 ∧
              Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8))

include h_odd_semidirect h_s3_to_s4 in
private lemma build_s4_tower_of_steps
    {R : Type} [Group R] [Finite R] [Group.HasMetacyclicSylowSubgroups R]
    (π_R : R →* Equiv.Perm (Fin 3))
    (hR_O3 : ¬ 3 ∣ Nat.card (R ⧸ Subgroup.pCore 3 R))
    (hπ_R_surj : Function.Surjective π_R) (hπ_R_ker3 : IsPGroup 3 π_R.ker)
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (ε : ℕ) (hε : ε = 3 ∨ ε = 7) :
    ∃ (ℓ₁ ℓ₂ q_aux : ℕ) (_ : ℓ₁.Prime) (_ : ℓ₂.Prime) (_ : q_aux.Prime)
      (L_R K₆ K₄ : IntermediateField ℚ (SeparableClosure ℚ))
      (hK₆LR : K₆ ≤ L_R) (hK₆K₄ : K₆ ≤ K₄)
      (_ : FiniteDimensional ℚ L_R) (_ : IsGalois ℚ L_R) (_ : FiniteDimensional ℚ K₆)
      (_ : IsGalois ℚ K₆) (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄)
      (e_R : R ≃* (L_R ≃ₐ[ℚ] L_R)) (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
      (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4)),
      ℓ₁ ≠ ℓ₂ ∧ ℓ₁ % 8 = ε ∧ ℓ₂ % 8 = ε ∧
      IsTotallyReal L_R ∧ HasDoubleSylowPlace L_R 3 ∧
      (∀ r ∈ B, IsUnramifiedAtPrime L_R r) ∧
      (∀ r : R, π_R r = e₆ ((IntermediateField.inclusion hK₆LR).restrictNormalHom (e_R r))) ∧
      (∃ m : ℕ, Module.finrank ℚ L_R / Module.finrank ℚ K₆ = 3 ^ m) ∧
      IsTotallyReal K₄ ∧
      (∀ σ : K₄ ≃ₐ[ℚ] K₄,
        TauCeti.symmetricGroupFourMatchingHom (e₄ σ) =
          e₆ ((IntermediateField.inclusion hK₆K₄).restrictNormalHom σ)) ∧
      (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
        (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
      (∀ (p : ℕ) (hp : p.Prime),
        p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
          IsUnramifiedAtPrime K₄ p ∨
          (let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
           ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
             w.asIdeal.ramificationIdx ℤ = 3)) ∧
      (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
        let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 4 ∧
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8) := by
  classical
  obtain ⟨ℓ₁, ℓ₂, E₂, hfinE₂, hgalE₂, hℓ₁, hℓ₂, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B,
    hℓ₁_mod8, hℓ₂_mod8, _, _, _, hE₂_deg, hE₂_real_raw, _, _, hE₂_unr_other, hE₂_ell_raw⟩ :=
    exists_real_quadratic_base B hε
  have _ := hfinE₂; have _ := hgalE₂
  have hE₂_real : IsTotallyReal E₂ := (isTotallyReal_iff E₂).mpr hE₂_real_raw
  have hℓ₁_mod4 : ℓ₁ % 4 = 3 := by rcases hε with rfl | rfl <;> omega
  have hℓ₂_mod4 : ℓ₂ % 4 = 3 := by rcases hε with rfl | rfl <;> omega
  have hE₂_unr : ∀ p : ℕ, p.Prime → p ≠ ℓ₁ → p ≠ ℓ₂ → IsUnramifiedAtPrime E₂ p :=
    fun p hp h1 h2 ↦ (isUnramifiedAtPrime_iff E₂ p).mpr (hE₂_unr_other p hp h1 h2)
  have hE₂_unr2 : IsUnramifiedAtPrime E₂ 2 := hE₂_unr 2 Nat.prime_two (by omega) (by omega)
  have hE₂_unr3 : IsUnramifiedAtPrime E₂ 3 := hE₂_unr 3 Nat.prime_three (by omega) (by omega)
  have hE₂_unrB : ∀ p ∈ B, IsUnramifiedAtPrime E₂ p := fun p hp ↦
    hE₂_unr p (hB_prime p hp) (fun h ↦ hℓ₁_B (h ▸ hp)) (fun h ↦ hℓ₂_B (h ▸ hp))
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N₃ : Subgroup R := Subgroup.pCore 3 R
  have hN₃_3 : IsPGroup 3 N₃ := Subgroup.isPGroup_pCore 3 R
  have _ : Group.IsMetacyclic N₃ :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hN₃_3).mp inferInstance
  obtain ⟨m, hm_ker⟩ := IsPGroup.iff_card.mp hπ_R_ker3
  have hcard_S3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm]; norm_num
  have hcard_R : Nat.card R = 6 * 3 ^ m := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π_R.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π_R hπ_R_surj).toEquiv,
      hcard_S3, hm_ker]
  have hN₃_idx2 : N₃.index = 2 ∧ Nat.card N₃ = 3 ^ (m + 1) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hN₃_3
    have hmul := N₃.card_mul_index
    rw [hcard_R, hk] at hmul
    have hnd3 : ¬ 3 ∣ N₃.index := by rwa [Subgroup.index_eq_card]
    have h2pow : 3 ^ k * N₃.index = 2 * 3 ^ (m + 1) := by
      calc 3 ^ k * N₃.index = 6 * 3 ^ m := hmul
        _ = 2 * 3 ^ (m + 1) := by rw [pow_succ]; ring
    have hdvd_idx2 : N₃.index ∣ 2 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hnd3).symm.pow_right (m + 1)).dvd_of_dvd_mul_right
        ⟨3 ^ k, by linarith⟩
    have hdvd_2_idx : 2 ∣ N₃.index :=
      ((by decide : Nat.Coprime 2 3).pow_right k).dvd_of_dvd_mul_left ⟨3 ^ (m + 1), by linarith⟩
    have hidx2 : N₃.index = 2 := Nat.dvd_antisymm hdvd_idx2 hdvd_2_idx
    rw [hidx2] at h2pow
    exact ⟨hidx2, by rw [hk]; omega⟩
  have hcop_N₃ : Nat.Coprime (Nat.card N₃) N₃.index := by
    rw [hN₃_idx2.1, hN₃_idx2.2]; exact (by decide : Nat.Coprime 3 2).pow_left (m + 1)
  obtain ⟨H₂, hN₃H₂⟩ := Subgroup.exists_right_complement'_of_coprime hcop_N₃
  have hcard_H₂ : Nat.card H₂ = 2 := by rw [← hN₃H₂.symm.index_eq_card, hN₃_idx2.1]
  have hcard_E₂ : Nat.card (E₂ ≃ₐ[ℚ] E₂) = 2 := by
    rw [IsGalois.card_aut_eq_finrank ℚ E₂, hE₂_deg]
  let eH₂ : H₂ ≃* (E₂ ≃ₐ[ℚ] E₂) := mulEquivOfCardTwo hcard_H₂ hcard_E₂
  let hLevi : LeviDecomposition H₂ N₃ :=
    leviDecomposition_iff_normal_and_isComplement'.mpr ⟨inferInstance, hN₃H₂.symm⟩
  let φ_R : (E₂ ≃ₐ[ℚ] E₂) →* MulAut N₃ := hLevi.conjAutHom.comp eH₂.symm.toMonoidHom
  let eSemiCongr : N₃ ⋊[hLevi.conjAutHom] H₂ ≃* N₃ ⋊[φ_R] (E₂ ≃ₐ[ℚ] E₂) :=
    SemidirectProduct.congr (MulEquiv.refl N₃) eH₂ fun h ↦ by ext n; simp [φ_R]
  let eR_semi : R ≃* N₃ ⋊[φ_R] (E₂ ≃ₐ[ℚ] E₂) :=
    hLevi.semidirectProductMulEquiv.symm.trans eSemiCongr
  let B_split : Finset ℕ := insert 2 (insert 3 (insert ℓ₁ (insert ℓ₂ B)))
  obtain ⟨L_R, hE₂LR, hfinLR, hgalLR, eSemiL, hLR_real, heSemi_res, hLR_split, hLR_unrB,
    hLR_double3, _⟩ :=
    h_odd_semidirect Nat.prime_three le_rfl N₃ hN₃_3 E₂ hE₂_real
      (by rw [hE₂_deg]; decide) hE₂_unr3 φ_R B_split
  have _ := hfinLR; have _ := hgalLR
  let e_R : R ≃* (L_R ≃ₐ[ℚ] L_R) := eR_semi.trans eSemiL
  have hLR_unr2 : IsUnramifiedAtPrime L_R 2 := hLR_unrB 2 (by simp [B_split]) hE₂_unr2
  have hLR_unr3 : IsUnramifiedAtPrime L_R 3 := hLR_unrB 3 (by simp [B_split]) hE₂_unr3
  have hLR_unrB' : ∀ r ∈ B, IsUnramifiedAtPrime L_R r := fun r hrB ↦
    hLR_unrB r (by simp [B_split, hrB]) (hE₂_unrB r hrB)
  obtain ⟨K₆, hK₆LR, hfinK₆, hgalK₆, e_K₆, he_K₆_compat, _, hK₆_unr, hK₆_real⟩ :=
    exists_subfield_of_surjective e_R π_R hπ_R_surj
  have _ := hfinK₆; have _ := hgalK₆
  let e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3) := e_K₆.symm
  have hcompat_R : ∀ r : R,
      π_R r = e₆ ((IntermediateField.inclusion hK₆LR).restrictNormalHom (e_R r)) := fun r ↦ by
    rw [← he_K₆_compat r, e_K₆.symm_apply_apply]
  have hE₂K₆ : E₂ ≤ K₆ := by
    refine le_of_restrictNormalHom_ker_le hE₂LR hK₆LR fun σ hσK₆ ↦ ?_
    let g : R := e_R.symm σ
    have hπg : π_R g = 1 := by
      have := hcompat_R g; rw [e_R.apply_symm_apply, hσK₆, map_one] at this; exact this
    have hg_N₃ : g ∈ N₃ :=
      (Subgroup.le_pCore_iff_of_normal (N := π_R.ker) (p := 3)).mpr hπ_R_ker3 hπg
    have hright1 : (eR_semi g).right = 1 := by
      change eH₂ ((hLevi.semidirectProductMulEquiv.symm g).right) = 1
      rw [hLevi.semidirectProductMulEquiv_symm_right, hLevi.leviFactor_of_mem_unipotent hg_N₃,
        map_one]
    rw [(e_R.apply_symm_apply σ).symm]
    exact (heSemi_res (eR_semi g).left (eR_semi g).right).trans hright1
  have hK₆_deg : Module.finrank ℚ K₆ = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K₆, Nat.card_congr e₆.toEquiv, hcard_S3]
  have hE₂_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
      ∀ (w : HeightOneSpectrum (𝓞 E₂)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1 := by
    intro p hp_mem hp; dsimp only
    let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
    intro w _
    have hrat_over : (ratPrimePlace p hp).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp (ratPrimePlace p hp).asIdeal).mpr ⟨rfl⟩
    have h := (hE₂_ell_raw p hp_mem).2 (ratPrimePlace p hp) w hrat_over
    exact ⟨h.1, h.2.1⟩
  have hK₆_ell_split : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
      let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
      let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
      ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1 := by
    intro p hp_mem hp
    refine splitsCompletely_descend_tower hE₂K₆ hK₆LR hp (hLR_split p hp ?_)
    rcases Finset.mem_insert.mp hp_mem with rfl | hp2
    · simp [B_split]
    · obtain rfl := Finset.mem_singleton.mp hp2; simp [B_split]
  obtain ⟨q_aux, hq_aux, K₄, hK₆K₄, hfinK₄, hgalK₄, e₄, _, hK₄_real, he₄_compat,
    hK₄_unr_set, hK₄_other, hK₄_ell⟩ :=
    h_s3_to_s4 B hB_prime hB_odd ℓ₁ ℓ₂ hℓ₁ hℓ₂ hℓ_ne hℓ₁_gt3 hℓ₂_gt3 hℓ₁_B hℓ₂_B
      hℓ₁_mod4 hℓ₂_mod4 E₂ hE₂_deg hE₂_ell K₆ hE₂K₆ (hK₆_real hLR_real) e₆
      (hK₆_unr 2 hLR_unr2) (hK₆_unr 3 hLR_unr3) (fun p hp ↦ hK₆_unr p (hLR_unrB' p hp))
      hK₆_ell_split (fun p hp _ _ h1 h2' ↦
        k6_other_ramification_three_of_quadratic_base E₂ K₆ hE₂K₆ hE₂_deg hK₆_deg hE₂_unr
          p hp h1 h2')
  have hdiv_LR : Module.finrank ℚ L_R / Module.finrank ℚ K₆ = 3 ^ m := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L_R, ← Nat.card_congr e_R.toEquiv, hcard_R, hK₆_deg,
      Nat.mul_div_right _ (by decide)]
  exact ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux, L_R, K₆, K₄, hK₆LR, hK₆K₄, hfinLR, hgalLR,
    hfinK₆, hgalK₆, hfinK₄, hgalK₄, e_R, e₆, e₄, hℓ_ne, hℓ₁_mod8, hℓ₂_mod8,
    hLR_real, hLR_double3, hLR_unrB', hcompat_R, ⟨m, hdiv_LR⟩, hK₄_real, he₄_compat,
    hK₄_unr_set, hK₄_other, hK₄_ell⟩

include h_odd_semidirect h_s3_to_s4 in
private lemma realize_branch5_s4_cover
    {G Q R : Type} [Group G] [Group Q] [Finite Q] [Group R] [Finite R]
    [Group.HasMetacyclicSylowSubgroups R]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (π_Q : Q →* Equiv.Perm (Fin 3)) (π_R : R →* Equiv.Perm (Fin 3))
    (hR_O3 : ¬ 3 ∣ Nat.card (R ⧸ Subgroup.pCore 3 R))
    (hπ_R_surj : Function.Surjective π_R) (hπ_R_ker3 : IsPGroup 3 π_R.ker)
    (hQ_cases :
      (∃ eQ : Q ≃* Equiv.Perm (Fin 4),
        π_Q = TauCeti.symmetricGroupFourMatchingHom.comp eQ.toMonoidHom) ∨
      (∃ α : Q →* Equiv.Perm (Fin 4), Function.Surjective α ∧ Nat.card α.ker = 2 ∧
        α.ker ≤ Subgroup.center Q ∧ (∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤) ∧
        Nonempty ((TauCeti.symmetricGroupFourMatchingHom.ker.comap α) ≃* QuaternionGroup 2) ∧
        π_Q = TauCeti.symmetricGroupFourMatchingHom.comp α))
    (eG : G ≃* (π_Q.comp (MonoidHom.fst Q R)).eqLocus (π_R.comp (MonoidHom.snd Q R))) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : G ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  rcases hQ_cases with ⟨eQ_S4, hπQ⟩ | ⟨α, hα_surj, hα_card, hα_cent, hα_frat, hq8, hπQ⟩
  · obtain ⟨ℓ₁, ℓ₂, _, hℓ₁, hℓ₂, _, L_R, K₆, K₄, hK₆LR, hK₆K₄, hfinLR, hgalLR,
      hfinK₆, hgalK₆, hfinK₄, hgalK₄, e_R, e₆, e₄, hℓ_ne, _, _, hLR_real, hLR_double3,
      hLR_unrB, hcompat_R, ⟨m, hdiv_LR⟩, hK₄_real, he₄_compat, ⟨_, _, hK₄_B⟩, _, hK₄_ell⟩ :=
      build_s4_tower_of_steps h_odd_semidirect h_s3_to_s4 π_R hR_O3 hπ_R_surj hπ_R_ker3
        B hB_prime hB_odd 3 (Or.inl rfl)
    have _ := hfinLR; have _ := hgalLR; have _ := hfinK₆; have _ := hgalK₆
    have _ := hfinK₄; have _ := hgalK₄
    have hdiv_K₄ : Module.finrank ℚ K₄ / Module.finrank ℚ K₆ = 4 := by
      rw [← IsGalois.card_aut_eq_finrank ℚ K₄, Nat.card_congr e₄.toEquiv,
        ← IsGalois.card_aut_eq_finrank ℚ K₆, Nat.card_congr e₆.toEquiv,
        Nat.card_perm, Nat.card_perm]; norm_num
    exact fiberProd_compositum_realization π_Q π_R eG h23 B hK₆K₄ hK₆LR e₆
      (eQ_S4.trans e₄.symm) e_R
      (fun q ↦ by rw [← he₄_compat, MulEquiv.trans_apply, e₄.apply_symm_apply, hπQ]; rfl)
      hcompat_R (by rw [hdiv_K₄, hdiv_LR]; exact (by decide : Nat.Coprime 4 3).pow_right m)
      (by rw [hdiv_LR]; exact (by decide : Nat.Coprime 3 2).pow_left m) (by rw [hdiv_K₄]; decide)
      (hasDoubleSylowPlace_two_of_s4_ell hℓ₁ hℓ₂ hℓ_ne K₄ e₄ hK₄_ell)
      hLR_double3 hK₄_real hLR_real hK₄_B hLR_unrB
  · obtain ⟨ε, hε_cases, hε_prop⟩ :=
      exists_epsilon_of_central_two_cover_perm_fin_four α hα_surj hα_card hα_cent hq8
    obtain ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux, L_R, K₆, K₄, hK₆LR, hK₆K₄, hfinLR, hgalLR,
      hfinK₆, hgalK₆, hfinK₄, hgalK₄, e_R, e₆, e₄, hℓ_ne, hℓ₁_mod8, hℓ₂_mod8,
      hLR_real, hLR_double3, hLR_unrB, hcompat_R, ⟨m, hdiv_LR⟩, hK₄_real, he₄_compat,
      ⟨hK₄_2, hK₄_3, hK₄_B⟩, hK₄_other, hK₄_ell⟩ :=
      build_s4_tower_of_steps h_odd_semidirect h_s3_to_s4 π_R hR_O3 hπ_R_surj hπ_R_ker3
        B hB_prime hB_odd ε hε_cases
    have _ := hfinLR; have _ := hgalLR; have _ := hfinK₆; have _ := hgalK₆
    have _ := hfinK₄; have _ := hgalK₄
    obtain ⟨L_Q, hK₄LQ, hfinLQ, hgalLQ, eLQ, hLQ_real, hLQ_compat, hLQ_unrB, hLQ_double2⟩ :=
      exists_central_two_cover_over_s4 α hα_surj hα_card hα_cent hα_frat hq8 ε
        (fun D hD x y hx hy hox hyx p hp ↦ by
          obtain ⟨x', y', h1, h2, h3, -⟩ := hε_prop D hD x y hx hy hox hyx p hp
          exact ⟨x', y', h1, h2, h3⟩)
        B hB_prime hB_odd ℓ₁ ℓ₂ q_aux hℓ₁ hℓ₂ hℓ_ne hℓ₁_mod8 hℓ₂_mod8 hq_aux
        K₄ hK₄_real e₄ hK₄_2 hK₄_3 hK₄_B hK₄_other hK₄_ell
    have _ := hfinLQ; have _ := hgalLQ
    have hK₆LQ : K₆ ≤ L_Q := hK₆K₄.trans hK₄LQ
    have hdiv_LQ : Module.finrank ℚ L_Q / Module.finrank ℚ K₆ = 8 := by
      have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm]; norm_num
      have hcardQ : Nat.card Q = 48 := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hα_surj).toEquiv,
          hcardS4, hα_card]
      rw [← IsGalois.card_aut_eq_finrank ℚ L_Q, Nat.card_congr eLQ.toEquiv, hcardQ,
        ← IsGalois.card_aut_eq_finrank ℚ K₆, Nat.card_congr e₆.toEquiv, Nat.card_perm]; norm_num
    exact fiberProd_compositum_realization π_Q π_R eG h23 B hK₆LQ hK₆LR e₆ eLQ.symm e_R
      (fun q ↦ by
        rw [restrictNormalHom_inclusion_trans hK₆K₄ hK₄LQ, ← he₄_compat, ← hLQ_compat,
          eLQ.apply_symm_apply, hπQ]; rfl)
      hcompat_R
      (by rw [hdiv_LQ, hdiv_LR]; exact (by decide : Nat.Coprime 8 3).pow_right m)
      (by rw [hdiv_LR]; exact (by decide : Nat.Coprime 3 2).pow_left m) (by rw [hdiv_LQ]; decide)
      hLQ_double2 hLR_double3 hLQ_real hLR_real hLQ_unrB hLR_unrB

include h_odd_semidirect h_two_three_homo h_s3_to_s4 in
/-- **Realization of finite solvable Sylow-metacyclic `{2, 3}`-groups** (conditional on the three
explicit (under standard Lean axioms) realization steps `h_odd_semidirect`, `h_two_three_homo`,
`h_s3_to_s4`):
every finite solvable Sylow-metacyclic `{2, 3}`-group `G : Type` is realized as the Galois group
of a totally real extension `L / ℚ` inside `SeparableClosure ℚ` satisfying
`HasDoubleSylowPlaces L` and unramified at every prime in `B` (assumed all prime `≥ 5`). -/
theorem exists_two_three_realization_of_steps
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3)
    (B : Finset ℕ) (hB : ∀ r ∈ B, r.Prime ∧ 5 ≤ r) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : G ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  classical
  have hB_prime : ∀ p ∈ B, p.Prime := fun p hp ↦ (hB p hp).1
  have hB_odd : ∀ p ∈ B, p ≠ 2 := fun p hp ↦ by have := (hB p hp).2; omega
  rcases two_three_sylowMetacyclic_cases G h23 with
    hG2 | hCase2 | hCase3 | hCase4 | hCase5
  · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Group.IsMetacyclic G :=
      (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hG2).mp inferInstance
    exact exists_metacyclic_pGroup_realization Nat.prime_two G hG2 B
  · rcases hCase2 with ⟨P₃, P₂, _, _, _, _, _, _, φ, hP₃, hP₂, ⟨eG⟩⟩
    obtain ⟨K, hfinK, hgalK, eK, hK_double, hK_real, hK_unr⟩ :=
      exists_metacyclic_pGroup_realization Nat.prime_two P₂ hP₂ (insert 3 B)
    have _ := hfinK; have _ := hgalK
    have hcop_K3 : Nat.Coprime (Module.finrank ℚ K) 3 := by
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hP₂
      rw [← IsGalois.card_aut_eq_finrank ℚ K, ← Nat.card_congr eK.toEquiv, hb]
      exact (by decide : Nat.Coprime 2 3).pow_left b
    let φ' : (K ≃ₐ[ℚ] K) →* MulAut P₃ := φ.comp eK.symm.toMonoidHom
    obtain ⟨L, _, hfinL, hgalL, eL, hL_real, _, _, hL_unrB, _, hL_double⟩ :=
      h_odd_semidirect Nat.prime_three le_rfl P₃ hP₃ K hK_real hcop_K3
        (hK_unr 3 (Finset.mem_insert_self 3 B)) φ' B
    let eSemi : P₃ ⋊[φ] P₂ ≃* P₃ ⋊[φ'] (K ≃ₐ[ℚ] K) :=
      SemidirectProduct.congr (MulEquiv.refl P₃) eK fun x ↦ by ext y; simp [φ']
    exact ⟨L, hfinL, hgalL, (eG.trans eSemi).trans eL, hL_double hK_double, hL_real,
      fun r hrB ↦ hL_unrB r hrB (hK_unr r (Finset.mem_insert_of_mem hrB))⟩
  · rcases hCase3 with ⟨k, P₃, _, _, _, φ, hk, hP₃, ⟨eG⟩⟩
    obtain ⟨L, hfinL, hgalL, eL, hL_double, hL_real, hL_unr⟩ :=
      h_two_three_homo k hk P₃ hP₃ φ B
    exact ⟨L, hfinL, hgalL, eG.trans eL, hL_double, hL_real, hL_unr⟩
  · rcases hCase4 with
      ⟨E, R, _, _, _, _, _, α, π_R, hα_surj, hα_card, hα_cent, hα_frat, hE_q8, hR_3, hπ_R_surj,
        ⟨eG⟩⟩
    exact realize_branch4_a4_cover h23 B hB_prime hB_odd α π_R hα_surj hα_card hα_cent hα_frat
      hE_q8 hR_3 hπ_R_surj eG
  · rcases hCase5 with
      ⟨Q, R, _, _, _, _, _, _, π_Q, π_R, _, hR_O3, hπ_R_surj, hπ_R_ker3, hQ_cases, ⟨eG⟩⟩
    exact realize_branch5_s4_cover h_odd_semidirect h_s3_to_s4 h23 B hB_prime hB_odd
      π_Q π_R hR_O3 hπ_R_surj hπ_R_ker3 hQ_cases eG

include h_odd_semidirect h_two_three_homo h_s3_to_s4 in
/-- **Sonn's inductive totally real realization with double Sylow places** (for `G : Type`,
conditional on the three (under standard Lean axioms) realization steps): every finite solvable
group
`G : Type` with
metacyclic Sylow subgroups is realized as the Galois group of a totally real extension `L / ℚ`
inside `SeparableClosure ℚ` satisfying `HasDoubleSylowPlaces L` and unramified at any finite set
`B` of primes `≥ 5`. -/
theorem exists_sonn_realization_of_steps
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Group.HasMetacyclicSylowSubgroups G]
    (B : Finset ℕ) (hB : ∀ r ∈ B, r.Prime ∧ 5 ≤ r) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : G ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  have hmain : ∀ (n : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
      [Group.HasMetacyclicSylowSubgroups G],
      Nat.card G = n → ∀ (B : Finset ℕ), (∀ r ∈ B, r.Prime ∧ 5 ≤ r) →
        ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
          (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : G ≃* (L ≃ₐ[ℚ] L)),
          HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro G _ _ _ _ hcardG B hB
      by_cases h5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G
      · obtain ⟨p₀, hp₀, hp₀5, hp₀_dvd⟩ := h5
        let S : Finset ℕ := (Nat.card G).primeFactors
        have hp₀_mem : p₀ ∈ S := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd, Nat.card_pos.ne'⟩
        have hS_ne : S.Nonempty := ⟨p₀, hp₀_mem⟩
        let p : ℕ := S.max' hS_ne
        have hp_mem : p ∈ S := Finset.max'_mem S hS_ne
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
        have hp5 : 5 ≤ p := hp₀5.trans (Finset.le_max' S p₀ hp₀_mem)
        have hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p := fun q hq hqdvd ↦
          Finset.le_max' S q (Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.card_pos.ne'⟩)
        have _ : Fact p.Prime := ⟨hp⟩
        obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
        obtain ⟨hP_norm, K_sub, hPK_comp, hK_lt, _, hK_lt_p⟩ :=
          exists_normal_sylow_of_largest_prime_ge_five hp hp5 hp_dvd hmax P
        have _ : P.toSubgroup.Normal := hP_norm
        have _ : Group.IsMetacyclic P := Group.HasMetacyclicSylowSubgroups.isMetacyclic_sylow p P
        have hB_ins : ∀ r ∈ insert p B, r.Prime ∧ 5 ≤ r := fun r hr ↦
          (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ ⟨hp, hp5⟩) (hB r)
        obtain ⟨K, hfinK, hgalK, eK, hK_double, hK_real, hK_unr⟩ :=
          ih (Nat.card K_sub) (hcardG ▸ hK_lt) K_sub rfl (insert p B) hB_ins
        have _ := hfinK; have _ := hgalK
        have hcop_Kp : Nat.Coprime (Module.finrank ℚ K) p := by
          rw [← IsGalois.card_aut_eq_finrank ℚ K, ← Nat.card_congr eK.toEquiv]
          exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ (hK_lt_p p hp hd).false).symm
        let eG_semi := (semidirectEquivOfNormalComplement hPK_comp).trans
          (semidirectCongr (MulEquiv.refl P.toSubgroup) eK)
        obtain ⟨L, _, hfinL, hgalL, eL, hL_real, _, _, hL_unrB, _, hL_double⟩ :=
          h_odd_semidirect hp (by omega) P.toSubgroup P.isPGroup K hK_real hcop_Kp
            (hK_unr p (Finset.mem_insert_self p B)) _ B
        exact ⟨L, hfinL, hgalL, eG_semi.trans eL, hL_double hK_double, hL_real,
          fun r hrB ↦ hL_unrB r hrB (hK_unr r (Finset.mem_insert_of_mem hrB))⟩
      · have h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 := fun p hp hdvd ↦ by
          have hlt5 : p < 5 := by by_contra! hge5; exact h5 ⟨p, hp, hge5, hdvd⟩
          have hge2 : 2 ≤ p := hp.two_le
          interval_cases p
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hp (by decide)
        exact exists_two_three_realization_of_steps h_odd_semidirect h_two_three_homo h_s3_to_s4
          G h23 B hB
  exact hmain (Nat.card G) G rfl B hB

include h_odd_semidirect h_two_three_homo h_s3_to_s4 in
/-- **Sonn's rational Brauer admissibility theorem** (conditional on the three explicit (Lean with
standard axioms)
realization steps `h_odd_semidirect`, `h_two_three_homo`, `h_s3_to_s4`): every finite solvable
group `G : Type u` with metacyclic Sylow subgroups is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_of_steps
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    IsBrauerAdmissibleGroup ℚ G := by
  refine isBrauerAdmissibleGroup_rat_of_type_zero (fun H _ _ _ _ ↦ ?_) G
  obtain ⟨L, hfinL, hgalL, e, hdouble, -, -⟩ :=
    exists_sonn_realization_of_steps h_odd_semidirect h_two_three_homo h_s3_to_s4 H ∅ (by simp)
  have _ := hfinL; have _ := hgalL
  exact isBrauerAdmissibleGroup_of_hasDoubleSylowPlaces e hdouble

end SonnSteps

/-! ### 4. Unconditional Assembly of Sonn's Theorem -/

private lemma exists_two_three_homocyclic_realization
    (k : ℕ) (hk : 1 ≤ k)
    (P₃ : Type) [Group P₃] [Finite P₃] [Group.IsMetacyclic P₃] (hP₃ : IsPGroup 3 P₃)
    (φ : P₃ →* MulAut (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)))) (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (_ : Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) ⋊[φ] P₃ ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧ IsTotallyReal L ∧ ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  classical
  have hexK := exists_metacyclic_pGroup_realization Nat.prime_three P₃ hP₃ (insert 2 B)
  rcases hexK with ⟨K, hfinK, hgalK, eK, hK_double, hK_real, hK_unr⟩
  have _ : FiniteDimensional ℚ K := hfinK
  have _ : IsGalois ℚ K := hgalK
  have hcop2 : Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) 2 := by
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP₃
    rw [← Nat.card_congr eK.toEquiv, hm]
    exact (by decide : Nat.Coprime 3 2).pow_left m
  let ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k))) :=
    φ.comp eK.symm.toMonoidHom
  have hexL := exists_homocyclic_rankTwo_realization K hK_real Nat.prime_two hk hcop2
    (hK_unr 2 (Finset.mem_insert_self 2 B)) ψ B
  rcases hexL with ⟨L, hKL, hfinL, hgalL, eL, hdeg_KL, hL_real, -, -, hunr_B, hL_double2⟩
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  let eSemi : Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) ⋊[φ] P₃ ≃*
      Multiplicative (ZMod (2 ^ k) × ZMod (2 ^ k)) ⋊[ψ] (K ≃ₐ[ℚ] K) :=
    SemidirectProduct.congr (MulEquiv.refl _) eK fun p₃ ↦
      MulEquiv.ext fun x ↦ by simp [ψ]
  have hL_double : HasDoubleSylowPlaces L :=
    hasDoubleSylowPlaces_of_coprime_pExtension hKL Nat.prime_two ⟨2 * k, hdeg_KL⟩ hL_double2
      hK_double
  exact ⟨L, hfinL, hgalL, eSemi.trans eL, hL_double, hL_real,
    fun r hrB ↦ hunr_B r hrB (hK_unr r (Finset.mem_insert_of_mem hrB))⟩

/-- **Sonn's rational solvable admissibility theorem (pure-proof under standard Lean axioms)**:
every finite solvable
group `G : Type u` whose Sylow subgroups are all metacyclic is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_of_sylow_metacyclic
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    IsBrauerAdmissibleGroup ℚ G :=
  isBrauerAdmissibleGroup_rat_of_steps (@exists_odd_metacyclic_coprime_realization)
    exists_two_three_homocyclic_realization exists_quartic_kummer_over_s3 G

end TauCeti.Algebra.SchacherSonnProof
