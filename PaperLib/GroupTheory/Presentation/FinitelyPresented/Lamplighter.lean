module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Two-Generated Non-Finitely-Presented Lamplighter Witness and `[F₂, F₂]`

This module constructs an explicit two-generated infinite group that is not finitely presented and
contrasts it with the commutator subgroup of the rank-two free group:

1. **Lamplighter witness**: the two-generated lamplighter group `(ℤ/2ℤ) ≀ ℤ`, presented by
   `a² = 1` and `[a, tᵏ a t⁻ᵏ] = 1` (`k ≥ 1`), is nontrivial, infinite, and finitely generated yet
   not finitely presented, separated via shift-invariant central extensions of `ℤ →₀ ZMod 2` by
   `ZMod 2`.
2. **Commutator subgroup of `F₂`**: by contrast, `commutator (FreeGroup (Fin 2))` equals the
   normal closure of the single commutator `⁅FreeGroup.of 0, FreeGroup.of 1⁆`, and is therefore
   finitely normally generated despite having infinite rank as a free group.

## Main declarations

* `PresentedGroup.lamplighterRelators`, `PresentedGroup.instInfiniteLamplighterRelators`,
  `PresentedGroup.instNontrivialLamplighterRelators`, `PresentedGroup.fg_lamplighterRelators`,
  `PresentedGroup.not_isFinitelyPresented_lamplighterRelators`: two-generated infinite
  non-finitely-presented lamplighter witness.
* `FreeGroup.commutator_fin_two_eq_normalClosure`,
  `FreeGroup.isFinitelyNormallyGenerated_commutator_fin_two`: single-relator normal generation of
  `[F₂, F₂]`.
-/

public section

open scoped commutatorElement

/-! ### 7. Explicit 2-Generated Non-Finitely-Presented Group Witness -/

section LamplighterWitness

/-- The defining relators of the 2-generated lamplighter group `(ℤ/2ℤ) ≀ ℤ` on generators
`0` (`a`) and `1` (`t`): `a² = 1` together with `[a, tᵏ a t⁻ᵏ] = 1` for all `1 ≤ k`. -/
def PresentedGroup.lamplighterRelators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of (0 : Fin 2) ^ 2} ∪
    {r | ∃ k : ℕ, 1 ≤ k ∧
      ⁅FreeGroup.of (0 : Fin 2),
        FreeGroup.of (1 : Fin 2) ^ k * FreeGroup.of (0 : Fin 2) *
          (FreeGroup.of (1 : Fin 2) ^ k)⁻¹⁆ = r}

/-- Unfolding lemma for `PresentedGroup.lamplighterRelators`. -/
theorem PresentedGroup.lamplighterRelators_def :
    PresentedGroup.lamplighterRelators =
      {FreeGroup.of (0 : Fin 2) ^ 2} ∪
        {r | ∃ k : ℕ, 1 ≤ k ∧
          ⁅FreeGroup.of (0 : Fin 2),
            FreeGroup.of (1 : Fin 2) ^ k * FreeGroup.of (0 : Fin 2) *
              (FreeGroup.of (1 : Fin 2) ^ k)⁻¹⁆ = r} := by
  rw [PresentedGroup.lamplighterRelators]

/-- Membership characterization for `PresentedGroup.lamplighterRelators`. -/
@[simp, grind =]
theorem PresentedGroup.mem_lamplighterRelators_iff {r : FreeGroup (Fin 2)} :
    r ∈ PresentedGroup.lamplighterRelators ↔
      r = FreeGroup.of (0 : Fin 2) ^ 2 ∨
        ∃ k : ℕ, 1 ≤ k ∧
          ⁅FreeGroup.of (0 : Fin 2),
            FreeGroup.of (1 : Fin 2) ^ k * FreeGroup.of (0 : Fin 2) *
              (FreeGroup.of (1 : Fin 2) ^ k)⁻¹⁆ = r := by
  simp [PresentedGroup.lamplighterRelators_def]

private def lamplighterToMultiplicativeInt :
    PresentedGroup PresentedGroup.lamplighterRelators →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![1, Multiplicative.ofAdd 1]) (by
    intro r hr
    rcases PresentedGroup.mem_lamplighterRelators_iff.mp hr with rfl | ⟨k, -, rfl⟩
    · simp
    · simp [commutatorElement_def, mul_comm])

namespace PresentedGroup

/-- The 2-generated lamplighter group `PresentedGroup PresentedGroup.lamplighterRelators` is
infinite, admitting a surjective homomorphism onto `Multiplicative ℤ` via `0 ↦ 1` and
`1 ↦ ofAdd 1`. -/
instance instInfiniteLamplighterRelators :
    Infinite (PresentedGroup PresentedGroup.lamplighterRelators) := by
  refine Infinite.of_surjective lamplighterToMultiplicativeInt fun n ↦
    ⟨PresentedGroup.of 1 ^ Multiplicative.toAdd n, ?_⟩
  rw [map_zpow, lamplighterToMultiplicativeInt, PresentedGroup.toGroup.of]
  simp [← ofAdd_zsmul]

/-- The 2-generated lamplighter group `PresentedGroup PresentedGroup.lamplighterRelators` is
nontrivial. -/
instance instNontrivialLamplighterRelators :
    Nontrivial (PresentedGroup PresentedGroup.lamplighterRelators) :=
  inferInstance

end PresentedGroup

/-- The 2-generated lamplighter group is finitely generated. -/
theorem PresentedGroup.fg_lamplighterRelators :
    Group.FG (PresentedGroup PresentedGroup.lamplighterRelators) :=
  inferInstance

private noncomputable def lamplighterCocycle (K : ℕ) (f g : ℤ →₀ ZMod 2) : ZMod 2 :=
  f.sum fun n c ↦ c * g (n + (K : ℤ))

private lemma lamplighterCocycle_single (K : ℕ) (m n : ℤ) :
    lamplighterCocycle K (Finsupp.single m 1) (Finsupp.single n 1) =
      if n = m + (K : ℤ) then 1 else 0 := by
  rw [lamplighterCocycle, Finsupp.sum_single_index (by simp), one_mul, Finsupp.single_apply]

private lemma zmodTwo_add_self (z : ZMod 2) : z + z = 0 := by fin_cases z <;> decide

private lemma zmodTwo_finsupp_add_self (f : ℤ →₀ ZMod 2) : f + f = 0 := by
  ext n; exact zmodTwo_add_self (f n)

@[ext]
private structure LamplighterCentralGroup (K : ℕ) where
  vec : ℤ →₀ ZMod 2
  central : ZMod 2

namespace PresentedGroup

private noncomputable instance instGroupLamplighterCentralGroup (K : ℕ) :
    Group (LamplighterCentralGroup K) where
  mul x y := ⟨x.vec + y.vec, x.central + y.central + lamplighterCocycle K x.vec y.vec⟩
  one := ⟨0, 0⟩
  inv x := ⟨x.vec, x.central + lamplighterCocycle K x.vec x.vec⟩
  mul_assoc x y z := by
    refine LamplighterCentralGroup.ext (add_assoc _ _ _) ?_
    change (x.central + y.central + lamplighterCocycle K x.vec y.vec) + z.central +
        lamplighterCocycle K (x.vec + y.vec) z.vec =
      x.central + (y.central + z.central + lamplighterCocycle K y.vec z.vec) +
        lamplighterCocycle K x.vec (y.vec + z.vec)
    have hL : lamplighterCocycle K (x.vec + y.vec) z.vec =
        lamplighterCocycle K x.vec z.vec + lamplighterCocycle K y.vec z.vec :=
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
    have hR : lamplighterCocycle K x.vec (y.vec + z.vec) =
        lamplighterCocycle K x.vec y.vec + lamplighterCocycle K x.vec z.vec := by
      simp only [lamplighterCocycle, Finsupp.coe_add, Pi.add_apply, mul_add]
      exact Finset.sum_add_distrib
    rw [hL, hR]; ring
  one_mul x := LamplighterCentralGroup.ext (zero_add _) (by
    change 0 + x.central + lamplighterCocycle K 0 x.vec = x.central
    rw [lamplighterCocycle, Finsupp.sum_zero_index]; ring)
  mul_one x := LamplighterCentralGroup.ext (add_zero _) (by
    change x.central + 0 + lamplighterCocycle K x.vec 0 = x.central
    simp [lamplighterCocycle])
  inv_mul_cancel x := LamplighterCentralGroup.ext (zmodTwo_finsupp_add_self x.vec) (by
    change (x.central + lamplighterCocycle K x.vec x.vec) + x.central +
        lamplighterCocycle K x.vec x.vec = 0
    have h1 := zmodTwo_add_self x.central
    have h2 := zmodTwo_add_self (lamplighterCocycle K x.vec x.vec)
    calc
      (x.central + lamplighterCocycle K x.vec x.vec) + x.central +
          lamplighterCocycle K x.vec x.vec
        = (x.central + x.central) +
            (lamplighterCocycle K x.vec x.vec + lamplighterCocycle K x.vec x.vec) := by ring
      _ = 0 := by rw [h1, h2, add_zero])

end PresentedGroup

private noncomputable def shiftVec (s : ℤ) : (ℤ →₀ ZMod 2) ≃+ (ℤ →₀ ZMod 2) :=
  Finsupp.domCongr (Equiv.addRight s)

private lemma shiftVec_apply (s : ℤ) (f : ℤ →₀ ZMod 2) (m : ℤ) :
    shiftVec s f m = f (m - s) := by simp [shiftVec, sub_eq_add_neg]

private lemma lamplighterCocycle_shiftVec (K : ℕ) (s : ℤ) (f g : ℤ →₀ ZMod 2) :
    lamplighterCocycle K (shiftVec s f) (shiftVec s g) = lamplighterCocycle K f g := by
  simp only [lamplighterCocycle, shiftVec, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change f n * (Finsupp.equivMapDomain (Equiv.addRight s) g) (Equiv.addRight s n + (K : ℤ)) =
    f n * g (n + (K : ℤ))
  rw [Finsupp.equivMapDomain_apply]
  congr 2; simp only [Equiv.addRight_symm, Equiv.coe_addRight]; ring

private noncomputable def shiftCentralHom (K : ℕ) :
    Multiplicative ℤ →* MulAut (LamplighterCentralGroup K) where
  toFun q :=
    { toFun := fun x ↦ ⟨shiftVec (Multiplicative.toAdd q) x.vec, x.central⟩
      invFun := fun x ↦ ⟨shiftVec (-(Multiplicative.toAdd q)) x.vec, x.central⟩
      left_inv := fun x ↦ LamplighterCentralGroup.ext (by ext m; simp [shiftVec_apply]) rfl
      right_inv := fun x ↦ LamplighterCentralGroup.ext (by ext m; simp [shiftVec_apply]) rfl
      map_mul' := fun x y ↦ LamplighterCentralGroup.ext
        (map_add (shiftVec (Multiplicative.toAdd q)) x.vec y.vec)
        (by
          change x.central + y.central + lamplighterCocycle K x.vec y.vec =
            x.central + y.central +
              lamplighterCocycle K (shiftVec (Multiplicative.toAdd q) x.vec)
                (shiftVec (Multiplicative.toAdd q) y.vec)
          rw [lamplighterCocycle_shiftVec]) }
  map_one' := MulEquiv.ext fun _ ↦
    LamplighterCentralGroup.ext (by ext m; simp [shiftVec_apply]) rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦
    LamplighterCentralGroup.ext (by ext m; simp [shiftVec_apply, sub_add_eq_sub_sub]) rfl

private lemma inr_conj_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (q : G) (n : N) :
    (SemidirectProduct.inr q : N ⋊[φ] G) * SemidirectProduct.inl n *
      (SemidirectProduct.inr q)⁻¹ = SemidirectProduct.inl (φ q n) := by
  rw [← map_inv]
  exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
    (by simp [SemidirectProduct.mul_right])

/-- **The 2-generated lamplighter group is NOT finitely presented.**
If it were finitely presented, B. H. Neumann's theorem would yield a finite subset `R₀` of
`lamplighterRelators` with the same normal closure, involving commutators `[a, tᵏ a t⁻ᵏ]` only up
to some bound `k < K`; the shift-invariant central extension of `ℤ →₀ ZMod 2` by `ZMod 2` with
cocycle `(f, g) ↦ ∑_n f(n) g(n + K)` satisfies every relator with `k < K` yet violates
`[a, tᴷ a t⁻ᴷ] = 1`. -/
theorem PresentedGroup.not_isFinitelyPresented_lamplighterRelators :
    ¬ Group.IsFinitelyPresented (PresentedGroup PresentedGroup.lamplighterRelators) := by
  intro _
  obtain ⟨R₀, hR₀sub, hR₀fin, hR₀eq⟩ :=
    PresentedGroup.exists_finite_subset_normalClosure_eq PresentedGroup.lamplighterRelators
  classical
  let idxFn : R₀ → ℕ := fun r ↦
    if h : r.1 = FreeGroup.of (0 : Fin 2) ^ 2 then 0
    else Classical.choose
      ((PresentedGroup.mem_lamplighterRelators_iff.mp (hR₀sub r.2)).resolve_left h)
  have : Fintype R₀ := hR₀fin.fintype
  let K : ℕ := 1 + Finset.univ.sup idxFn
  have hK1 : 1 ≤ K := Nat.le_add_right 1 _
  let E := LamplighterCentralGroup K ⋊[shiftCentralHom K] Multiplicative ℤ
  let α : E := SemidirectProduct.inl ⟨Finsupp.single 0 1, 0⟩
  let τ : E := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  let ψ : FreeGroup (Fin 2) →* E := FreeGroup.lift ![α, τ]
  have hψ0 : ψ (FreeGroup.of 0) = α := FreeGroup.lift_apply_of
  have hψ1 : ψ (FreeGroup.of 1) = τ := FreeGroup.lift_apply_of
  have hconj_pow : ∀ k : ℕ,
      τ ^ k * α * (τ ^ k)⁻¹ = SemidirectProduct.inl ⟨Finsupp.single (k : ℤ) 1, 0⟩ := fun k ↦ by
    have hτk : τ ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ)) := by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
    rw [hτk, inr_conj_inl]
    congr 1
    refine LamplighterCentralGroup.ext ?_ rfl
    change shiftVec (k : ℤ) (Finsupp.single 0 1) = Finsupp.single (k : ℤ) 1
    simp [shiftVec]
  have hα_sq : α ^ 2 = 1 := by
    rw [sq, ← map_mul]
    have h1 : (⟨Finsupp.single 0 1, 0⟩ : LamplighterCentralGroup K) *
        ⟨Finsupp.single 0 1, 0⟩ = 1 :=
      LamplighterCentralGroup.ext (zmodTwo_finsupp_add_self _) (by
        change (0 : ZMod 2) + 0 + lamplighterCocycle K (Finsupp.single 0 1) (Finsupp.single 0 1) = 0
        rw [lamplighterCocycle_single]
        have hne : (0 : ℤ) ≠ (K : ℤ) := by omega
        simp [hne])
    rw [h1, map_one]
  have hR₀_ker : Subgroup.normalClosure R₀ ≤ ψ.ker :=
    Subgroup.normalClosure_le_normal fun r hr ↦ by
      change ψ r = 1
      by_cases hsq : r = FreeGroup.of (0 : Fin 2) ^ 2
      · subst hsq; rw [map_pow, hψ0, hα_sq]
      · have hex := (PresentedGroup.mem_lamplighterRelators_iff.mp (hR₀sub hr)).resolve_left hsq
        set k := Classical.choose hex
        obtain ⟨hk1, hk_eq⟩ := Classical.choose_spec hex
        let rElem : R₀ := ⟨r, hr⟩
        have hk_le : k ≤ Finset.univ.sup idxFn := by
          have hidx : idxFn rElem = k := by simp [rElem, idxFn, hsq, k]
          exact hidx ▸ Finset.le_sup (Finset.mem_univ rElem)
        have hk_lt : k < K := by omega
        rw [← hk_eq, map_commutatorElement, map_mul, map_mul, map_pow, map_inv, map_pow,
          hψ0, hψ1, hconj_pow k]
        change ⁅(SemidirectProduct.inl ⟨Finsupp.single 0 1, 0⟩ : E),
            SemidirectProduct.inl (⟨Finsupp.single (k : ℤ) 1, 0⟩ : LamplighterCentralGroup K)⁆ = 1
        rw [← map_commutatorElement]
        have hcomm : (⟨Finsupp.single 0 1, 0⟩ : LamplighterCentralGroup K) *
            ⟨Finsupp.single (k : ℤ) 1, 0⟩ =
            ⟨Finsupp.single (k : ℤ) 1, 0⟩ * ⟨Finsupp.single 0 1, 0⟩ :=
          LamplighterCentralGroup.ext (add_comm _ _) (by
            change (0 : ZMod 2) + 0 +
                lamplighterCocycle K (Finsupp.single 0 1) (Finsupp.single (k : ℤ) 1) =
              0 + 0 + lamplighterCocycle K (Finsupp.single (k : ℤ) 1) (Finsupp.single 0 1)
            rw [lamplighterCocycle_single, lamplighterCocycle_single]
            have hne₁ : (k : ℤ) ≠ (K : ℤ) := by omega
            have hne₂ : (0 : ℤ) ≠ (k : ℤ) + (K : ℤ) := by omega
            simp [hne₁, hne₂])
        rw [commutatorElement_eq_one_iff_mul_comm.mpr hcomm, map_one]
  let rK : FreeGroup (Fin 2) :=
    ⁅FreeGroup.of (0 : Fin 2),
      FreeGroup.of (1 : Fin 2) ^ K * FreeGroup.of (0 : Fin 2) *
        (FreeGroup.of (1 : Fin 2) ^ K)⁻¹⁆
  have hrK_mem : rK ∈ Subgroup.normalClosure R₀ := by
    rw [hR₀eq]
    exact Subgroup.subset_normalClosure (Or.inr ⟨K, hK1, rfl⟩)
  have hψ_rK : ψ rK = 1 := MonoidHom.mem_ker.mp (hR₀_ker hrK_mem)
  change ψ ⁅FreeGroup.of 0, FreeGroup.of 1 ^ K * FreeGroup.of 0 * (FreeGroup.of 1 ^ K)⁻¹⁆ = 1
    at hψ_rK
  rw [map_commutatorElement, map_mul, map_mul, map_pow, map_inv, map_pow, hψ0, hψ1,
    hconj_pow K] at hψ_rK
  have hinl_eq : SemidirectProduct.inl
      ⁅(⟨Finsupp.single 0 1, 0⟩ : LamplighterCentralGroup K),
        ⟨Finsupp.single (K : ℤ) 1, 0⟩⁆ = (SemidirectProduct.inl 1 : E) := by
    rw [map_commutatorElement, map_one]; exact hψ_rK
  have hcentral := congrArg LamplighterCentralGroup.central
    (commutatorElement_eq_one_iff_mul_comm.mp (SemidirectProduct.inl_injective hinl_eq))
  change (0 : ZMod 2) + 0 +
      lamplighterCocycle K (Finsupp.single 0 1) (Finsupp.single (K : ℤ) 1) =
    0 + 0 + lamplighterCocycle K (Finsupp.single (K : ℤ) 1) (Finsupp.single 0 1) at hcentral
  rw [lamplighterCocycle_single, lamplighterCocycle_single] at hcentral
  have hne₂ : (0 : ℤ) ≠ (K : ℤ) + (K : ℤ) := by omega
  simp only [zero_add, ↓reduceIte, hne₂] at hcentral
  exact one_ne_zero hcentral

/-- The commutator subgroup of `FreeGroup (Fin 2)` equals the normal closure of the single
commutator `⁅FreeGroup.of 0, FreeGroup.of 1⁆`. -/
theorem FreeGroup.commutator_fin_two_eq_normalClosure :
    commutator (FreeGroup (Fin 2)) =
      Subgroup.normalClosure {⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} := by
  set c := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  set N := Subgroup.normalClosure ({c} : Set (FreeGroup (Fin 2)))
  refine le_antisymm ?_ ?_
  · let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N
    have hc : Commute (π (FreeGroup.of 0)) (π (FreeGroup.of 1)) := by
      rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff c).mpr (Subgroup.subset_normalClosure (Set.mem_singleton c))
    have hcent_gen : ∀ i : Fin 2, Subgroup.centralizer {π (FreeGroup.of i)} = ⊤ := fun i ↦ by
      rw [eq_top_iff, ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N),
        Subgroup.map_le_iff_le_comap, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      change π (FreeGroup.of j) ∈ Subgroup.centralizer {π (FreeGroup.of i)}
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      fin_cases i <;> fin_cases j
      · rfl
      · exact hc.eq
      · exact hc.symm.eq
      · rfl
    have hcomm_quot : ∀ x y : FreeGroup (Fin 2) ⧸ N, x * y = y * x := fun x y ↦ by
      have htop : Subgroup.centralizer {x} = ⊤ := by
        rw [eq_top_iff, ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N),
          Subgroup.map_le_iff_le_comap, ← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        change π (FreeGroup.of i) ∈ Subgroup.centralizer {x}
        rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff.mp hz]
        have hx_cent : x ∈ Subgroup.centralizer {π (FreeGroup.of i)} :=
          (hcent_gen i).symm ▸ Subgroup.mem_top x
        exact ((Subgroup.mem_centralizer_iff.mp hx_cent) _ (Set.mem_singleton _)).symm
      have hy_cent : y ∈ Subgroup.centralizer {x} := htop.symm ▸ Subgroup.mem_top y
      exact (Subgroup.mem_centralizer_iff.mp hy_cent) x (Set.mem_singleton x)
    have : IsMulCommutative (FreeGroup (Fin 2) ⧸ N) := ⟨⟨hcomm_quot⟩⟩
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp this
  · refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The commutator subgroup of `FreeGroup (Fin 2)` is finitely normally generated (despite having
infinite rank as a free group). -/
theorem FreeGroup.isFinitelyNormallyGenerated_commutator_fin_two :
    (commutator (FreeGroup (Fin 2))).IsFinitelyNormallyGenerated :=
  ⟨{⁅FreeGroup.of 0, FreeGroup.of 1⁆}, Set.finite_singleton _,
    FreeGroup.commutator_fin_two_eq_normalClosure.symm⟩

end LamplighterWitness

end
