module

public import PaperLib.GroupTheory.GroupAction.ComplexReflectionGroup.ExceptionalRealization
public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import PaperLib.GroupTheory.ComplexReflectionGroup.ShephardTodd

import PaperLib.Meta.Megatheorem
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Shephard–Todd Classification of Irreducible Complex Reflection Groups

This module connects the imprimitive monomial family `ComplexReflectionGroup.imprimitiveGroupG`
($G(de, e, r)$), the Type $A_r$ zero-sum hyperplane actions
`ComplexReflectionGroup.permZeroSumLinearEquiv` ($S_{r+1} \curvearrowright H_0(\mathbb{C}, r+1)$),
and the $34$ primitive exceptional labels `ComplexReflectionGroup.ShephardToddPrimitive`
($G_4, \ldots, G_{37}$).

Under standard Lean axioms, we prove:
1. Exact order formulas `Nat.card (imprimitiveGroupG1 ℂ (Fin r) m) = m ^ r * r.factorial` and
   `Nat.card (imprimitiveGroupG ℂ (Fin r) d e) = d * (d * e) ^ (r - 1) * r.factorial`.
2. That for `2 ≤ n`, `(permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range` is a finite nontrivial
   irreducible complex reflection group of rank `n - 1` and order `n.factorial`.
3. That at rank `r = 4`, `(permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range` has order `120`,
   which equals neither `Nat.card (imprimitiveGroupG ℂ (Fin 4) d e)` for any `1 ≤ d, e` nor
   `P.groupOrder` for any `P : ShephardToddPrimitive` of rank `4` (demonstrating the necessity of
   the Type $A_r$ branch alongside $G(de, e, r)$ and $G_4, \ldots, G_{37}$).

We also declare the atomic published Shephard–Todd (1954) classification `megatheorem`
`ComplexReflectionGroup.shephard_todd_classification` (`Canad. J. Math. 6 (1954), 274–304`).

## Main definitions

* `LinearEquiv.conjMulEquiv`: group isomorphism `(V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W)` induced by
  `φ : V ≃ₗ[K] W`.

## Main results

* `LinearEquiv.det_conjMulEquiv`: conjugation by `φ : V ≃ₗ[K] W` preserves `LinearEquiv.det`.
* `ComplexReflectionGroup.card_imprimitiveGroupG1_complex`,
  `ComplexReflectionGroup.card_imprimitiveGroupG_complex`: exact cardinalities of $G(m, 1, r)$ and
  $G(de, e, r)$ over $\mathbb{C}$.
* `ComplexReflectionGroup.permZeroSumLinearEquiv_injective`,
  `ComplexReflectionGroup.card_range_permZeroSumLinearEquiv`,
  `ComplexReflectionGroup.finrank_zeroSumHyperplane_complex`,
  `ComplexReflectionGroup.isReflectionGroup_range_permZeroSumLinearEquiv`: Type $A_{n-1}$
  faithfulness, exact order $n!$, rank $n - 1$, and reflection generation.
* `ComplexReflectionGroup.shephard_todd_classification`: atomic `megatheorem` formalizing
  Shephard–Todd (1954).
* `ComplexReflectionGroup.not_order_120_imprimitive_or_shephardTodd_rank_four`: separation of the
  rank-$4$ symmetric reflection group $S_5$ (order $120$) from all $G(de, e, 4)$ and all rank-$4$
  primitive groups $G_{28}, \ldots, G_{32}$.
* `ComplexReflectionGroup.not_isConjugate_groupG8_groupG13`,
  `ComplexReflectionGroup.not_isConjugate_groupG10_groupG15`: determinant-exponent separations of
  $G_8$ from $G_{13}$ and $G_{10}$ from $G_{15}$.
* `ComplexReflectionGroup.finite_realization_G4`, `ComplexReflectionGroup.card_realization_G4`,
  `ComplexReflectionGroup.card_center_realization_G4`,
  `ComplexReflectionGroup.isIrreducible_realization_G4`, `ComplexReflectionGroup.ground_witness_G4`:
  concrete normal-$Q_8$ ($\mathrm{SL}_2(\mathbb{F}_3)$) structure and ground witness for $G_4$.
* `ComplexReflectionGroup.not_satisfies_exceptional_imprimitive_G_one_twelve`: separation of the
  order-$24$ imprimitive group $G(12, 12, 2)$ from every exceptional realization $G_4$–$G_{37}$.
* `ComplexReflectionGroup.ground_witness_imprimitive_G212`,
  `ComplexReflectionGroup.ground_witness_typeA4`,
  `ComplexReflectionGroup.sharpness_shephard_todd_hypotheses`: ground witnesses for the imprimitive
  and Type $A$ branches and sharpness of all four hypotheses of `shephard_todd_classification`.

## References

* G. C. Shephard and J. A. Todd, *Finite unitary reflection groups*, Canad. J. Math. 6 (1954),
  274–304.
* G. I. Lehrer and D. E. Taylor, *Unitary Reflection Groups*, Austral. Math. Soc. Lect. Ser. 20,
  Cambridge Univ. Press, 2009.
-/

public section

namespace LinearEquiv

/-- Conjugation group isomorphism `(V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W)` induced by a `K`-linear equivalence
`φ : V ≃ₗ[K] W`, sending `g` to `φ ∘ g ∘ φ⁻¹`. -/
def conjMulEquiv {K V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (φ : V ≃ₗ[K] W) : (V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W) where
  toFun g := φ.symm.trans (g.trans φ)
  invFun h := φ.trans (h.trans φ.symm)
  left_inv g := by ext v; simp
  right_inv h := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp

@[simp, grind =]
theorem conjMulEquiv_apply {K V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (φ : V ≃ₗ[K] W) (g : V ≃ₗ[K] V) (w : W) :
    conjMulEquiv φ g w = φ (g (φ.symm w)) := by rfl

/-- Conjugation along a `K`-linear equivalence `φ : V ≃ₗ[K] W` preserves determinants. -/
@[simp]
theorem det_conjMulEquiv {K V W : Type*} [CommRing K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (φ : V ≃ₗ[K] W) (g : V ≃ₗ[K] V) :
    (conjMulEquiv φ g).det = g.det := by
  apply Units.ext
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det,
    show (conjMulEquiv φ g).toLinearMap =
        φ.toLinearMap ∘ₗ g.toLinearMap ∘ₗ φ.symm.toLinearMap from LinearMap.ext fun _ ↦ rfl,
    LinearMap.det_conj]

end LinearEquiv

namespace ComplexReflectionGroup

open PaperLib.ComplexReflectionGroup

section OrdersAndTypeA

/-- Exact order of $G(m, 1, r)$ over $\mathbb{C}$ for `1 ≤ m`:
`Nat.card (imprimitiveGroupG1 ℂ (Fin r) m) = m ^ r * r.factorial`. -/
theorem card_imprimitiveGroupG1_complex {m r : ℕ} (hm : 1 ≤ m) :
    Nat.card (imprimitiveGroupG1 ℂ (Fin r) m) = m ^ r * r.factorial := by
  have _ : NeZero m := ⟨by omega⟩
  rw [← Nat.card_congr (monomialSemidirectMulEquiv (R := ℂ) (ι := Fin r) m).toEquiv,
    SemidirectProduct.card, Nat.card_fun, Complex.card_rootsOfUnity, Nat.card_perm, Nat.card_fin]

/-- Exact order of the Shephard–Todd imprimitive reflection group $G(de, e, r)$ over $\mathbb{C}$
for `1 ≤ r`, `1 ≤ d`, and `1 ≤ e`:
`Nat.card (imprimitiveGroupG ℂ (Fin r) d e) = d * (d * e) ^ (r - 1) * r.factorial`. -/
theorem card_imprimitiveGroupG_complex {d e r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Nat.card (imprimitiveGroupG ℂ (Fin r) d e) = d * (d * e) ^ (r - 1) * r.factorial := by
  have hde : 1 ≤ d * e := Nat.mul_pos hd he
  have _ : NeZero (d * e) := ⟨by omega⟩
  have _ : NeZero e := ⟨by omega⟩
  set G₁ := imprimitiveGroupG1 ℂ (Fin r) (d * e)
  set H := (imprimitiveGroupG ℂ (Fin r) d e).subgroupOf G₁
  let χ : G₁ →* ℂˣ :=
    (powMonoidHom d).comp (imprimitiveDiagDetChar (R := ℂ) (ι := Fin r) (d * e))
  have hH_eq : H = χ.ker := imprimitiveGroupG_eq_ker_pow_imprimitiveDiagDetChar d e
  have hrange : χ.range = rootsOfUnity e ℂ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨g, hg⟩, rfl⟩
      rcases mem_imprimitiveGroupG1_iff.mp hg with ⟨u, σ, rfl⟩
      rw [mem_rootsOfUnity]
      change ((imprimitiveDiagDetChar (d * e)
        ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ, _⟩) ^ d) ^ e = 1
      rw [imprimitiveDiagDetChar_monomialLinearEquiv, ← pow_mul, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ (mem_rootsOfUnity (d * e) (u i : ℂˣ)).mp (u i).2
    · intro ζ hζ
      have hprim := isPrimitiveRoot_primRootUnits (m := d * e) (by omega)
      let ξ : ℂˣ := primRootUnits (d * e)
      have hprim_e : IsPrimitiveRoot (ξ ^ d) e :=
        hprim.pow (Nat.mul_pos hd he) rfl
      have hmem_zpow : ζ ∈ Subgroup.zpowers (ξ ^ d) := by
        have hsub : Subgroup.zpowers (ξ ^ d) ≤ rootsOfUnity e ℂ := by
          rw [Subgroup.zpowers_le, mem_rootsOfUnity]
          exact hprim_e.pow_eq_one
        have hfin_r : Finite (rootsOfUnity e ℂ) := inferInstance
        have heq_sub : Subgroup.zpowers (ξ ^ d) = rootsOfUnity e ℂ := by
          apply Subgroup.eq_of_le_of_card_ge hsub
          rw [Complex.card_rootsOfUnity, Nat.card_zpowers, hprim_e.eq_orderOf]
        rwa [← heq_sub] at hζ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem_zpow
      let i₀ : Fin r := ⟨0, hr⟩
      let u : Fin r → rootsOfUnity (d * e) ℂ :=
        Pi.mulSingle i₀ ⟨ξ ^ k, by
          rw [mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
            hprim.pow_eq_one, one_zpow]⟩
      let g₀ : G₁ := ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) 1,
        mem_imprimitiveGroupG1_iff.mpr ⟨u, 1, rfl⟩⟩
      refine ⟨g₀, ?_⟩
      change (imprimitiveDiagDetChar (d * e) g₀) ^ d = (ξ ^ d) ^ k
      rw [imprimitiveDiagDetChar_monomialLinearEquiv]
      have hprod : (∏ i : Fin r, (u i : ℂˣ)) = ξ ^ k := by
        rw [Finset.prod_eq_single i₀]
        · simp [u]
        · intro j _ hji
          simp [u, Pi.mulSingle_eq_of_ne hji]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i₀))
      rw [hprod, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
  have hindex : H.index = e := by
    rw [hH_eq, Subgroup.index_ker]
    have hcard_eq : Nat.card χ.range = Nat.card (rootsOfUnity e ℂ) := by rw [hrange]
    rw [hcard_eq, Complex.card_rootsOfUnity]
  have hlag : Nat.card H * H.index = Nat.card G₁ := Subgroup.card_mul_index H
  have hcard_H : Nat.card H = Nat.card (imprimitiveGroupG ℂ (Fin r) d e) :=
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (imprimitiveGroupG_le_imprimitiveGroupG1 d e)).toEquiv
  rw [hcard_H, hindex, card_imprimitiveGroupG1_complex hde] at hlag
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hrhs : (d * e) ^ (r' + 1) * (r' + 1).factorial =
      (d * (d * e) ^ r' * (r' + 1).factorial) * e := by
    rw [pow_succ]
    ring
  rw [hrhs] at hlag
  simpa using Nat.eq_of_mul_eq_mul_right he hlag

/-- For every finite index type `ι`, `permZeroSumLinearEquiv` over `ℂ` is injective. -/
theorem permZeroSumLinearEquiv_injective {ι : Type*} [Fintype ι] :
    Function.Injective (permZeroSumLinearEquiv (R := ℂ) (ι := ι)) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  by_contra hne
  have hex : ∃ i : ι, σ i ≠ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let v : zeroSumHyperplane ℂ ι :=
    ⟨Pi.single i 1 - Pi.single (σ i) 1, by simp [mem_zeroSumHyperplane_iff]⟩
  have hv_eq : (permZeroSumLinearEquiv (R := ℂ) (ι := ι) σ v : ι → ℂ) = v.1 :=
    congrArg Subtype.val (LinearEquiv.congr_fun hσ v)
  have heval := congr_fun hv_eq (σ i)
  rw [coe_permZeroSumLinearEquiv_apply, permLinearEquiv_apply, Equiv.Perm.inv_def,
    σ.symm_apply_apply] at heval
  simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi,
    Pi.single_eq_of_ne hi.symm] at heval
  norm_num at heval

/-- Exact order `Nat.card (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range = n.factorial` for
every `n : ℕ`. -/
theorem card_range_permZeroSumLinearEquiv (n : ℕ) :
    Nat.card (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range = n.factorial := by
  have hbij : Function.Bijective
      (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).rangeRestrict :=
    ⟨fun _ _ h ↦ permZeroSumLinearEquiv_injective (congrArg Subtype.val h),
      (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).rangeRestrict_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_perm, Nat.card_fin]

/-- Dimension `Module.finrank ℂ (zeroSumHyperplane ℂ (Fin n)) = n - 1` for `1 ≤ n`. -/
theorem finrank_zeroSumHyperplane_complex {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (zeroSumHyperplane ℂ (Fin n)) = n - 1 := by
  have hunit : IsUnit (Fintype.card (Fin n) : ℂ) := by
    rw [Fintype.card_fin]
    exact Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
  have hcompl := isCompl_diagOneSubspace_zeroSumHyperplane (R := ℂ) (ι := Fin n) hunit
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  have h1_ne : (1 : Fin n → ℂ) ≠ 0 := fun h ↦
    one_ne_zero (congr_fun h ⟨0, hn⟩)
  have hdiag : Module.finrank ℂ (diagOneSubspace ℂ (Fin n)) = 1 := by
    rw [diagOneSubspace_def, finrank_span_singleton h1_ne]
  have htot : Module.finrank ℂ (Fin n → ℂ) = n := by simp
  omega

private lemma isReflection_permZeroSumLinearEquiv_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n) (Equiv.swap i j)).IsReflection := by
  let α : zeroSumHyperplane ℂ (Fin n) :=
    ⟨Pi.single i 1 - Pi.single j 1, by simp [mem_zeroSumHyperplane_iff]⟩
  have hα_ne : α ≠ 0 := fun h ↦ by
    have hi := congr_fun (congrArg Subtype.val h) i
    simp [α, hij] at hi
  rw [LinearEquiv.isReflection_iff]
  have hrange : LinearMap.range
      (LinearMap.id - (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)
        (Equiv.swap i j)).toLinearMap) = (ℂ ∙ α) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hvec : v - permZeroSumLinearEquiv (R := ℂ) (ι := Fin n) (Equiv.swap i j) v =
          (v.1 i - v.1 j) • α := by
        apply Subtype.ext
        ext k
        simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, coe_permZeroSumLinearEquiv_apply, permLinearEquiv_apply, Equiv.Perm.inv_def,
          Equiv.symm_swap, α]
        rcases eq_or_ne k i with rfl | hki
        · simp [hij]
        · rcases eq_or_ne k j with rfl | hkj
          · simp [hij.symm]
          · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, hvec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨((2 : ℂ)⁻¹) • α, ?_⟩
      apply Subtype.ext
      ext k
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        coe_permZeroSumLinearEquiv_apply, permLinearEquiv_apply, Equiv.Perm.inv_def,
        Equiv.symm_swap, α]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]; norm_num
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hij.symm]; norm_num
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hrange, finrank_span_singleton hα_ne]

/-- For every `n : ℕ`, `(permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range` is a complex
reflection group on `zeroSumHyperplane ℂ (Fin n)`. -/
theorem isReflectionGroup_range_permZeroSumLinearEquiv (n : ℕ) :
    (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range.IsReflectionGroup := by
  set G := (permZeroSumLinearEquiv (R := ℂ) (ι := Fin n)).range
  refine le_antisymm G.reflectionSubgroup_le ?_
  rintro _ ⟨σ, rfl⟩
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      rw [map_one]
      exact G.reflectionSubgroup.one_mem
  | swap_mul τ x y hxy ih =>
      rw [map_mul]
      refine G.reflectionSubgroup.mul_mem ?_ ih
      exact Subgroup.subset_closure (Subgroup.mem_reflections_iff.mpr
        ⟨⟨Equiv.swap x y, rfl⟩, isReflection_permZeroSumLinearEquiv_swap hxy⟩)

end OrdersAndTypeA

section Classification

/-- **Shephard–Todd Classification of Finite Irreducible Complex Reflection Groups**
(G. C. Shephard and J. A. Todd, *Finite unitary reflection groups*, Canad. J. Math. 6 (1954),
274–304): every finite nontrivial irreducible complex reflection group `G ≤ GL_ℂ(V)` on a
finite-dimensional complex vector space `V` of dimension `r = Module.finrank ℂ V` falls into one of
three classes:
1. **Imprimitive monomial family $G(de, e, r)$**: conjugate via `φ : V ≃ₗ[ℂ] (Fin r → ℂ)` to
   `imprimitiveGroupG ℂ (Fin r) d e` with `2 ≤ d * e` (forcing `1 ≤ d`, `1 ≤ e`),
   `(d * e, e, r) ≠ (2, 2, 2)`, and `r = 1 → e = 1`;
2. **Primitive Type $A_r$ symmetric family ($r \ge 4$)**: conjugate via
   `φ : V ≃ₗ[ℂ] zeroSumHyperplane ℂ (Fin (r + 1))` to
   `(permZeroSumLinearEquiv (R := ℂ) (ι := Fin (r + 1))).range`;
3. **The $34$ exceptional primitive groups $G_4, \ldots, G_{37}$**: conjugate via
   `φ : V ≃ₗ[ℂ] (Fin P.rank → ℂ)` to the canonical unitary reflection realization
   `shephardToddRealization P` of a label `P : ShephardToddPrimitive` with `P.rank = r`,
   `Nat.card G = P.groupOrder`, and `Nat.card (Subgroup.center G) = P.centerOrder`. -/
megatheorem shephard_todd_classification
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G]
    (hG_ne_bot : G ≠ ⊥)
    (hRefl : G.IsReflectionGroup)
    (hIrr : G.linearRepresentation.IsIrreducible) :
    (∃ (d e : ℕ) (φ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)),
      2 ≤ d * e ∧ (d * e, e, Module.finrank ℂ V) ≠ (2, 2, 2) ∧
      (Module.finrank ℂ V = 1 → e = 1) ∧
      G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
        imprimitiveGroupG ℂ (Fin (Module.finrank ℂ V)) d e) ∨
    (∃ φ : V ≃ₗ[ℂ] zeroSumHyperplane ℂ (Fin (Module.finrank ℂ V + 1)),
      4 ≤ Module.finrank ℂ V ∧
      G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
        (permZeroSumLinearEquiv (R := ℂ) (ι := Fin (Module.finrank ℂ V + 1))).range) ∨
    (∃ (P : ShephardToddPrimitive) (φ : V ≃ₗ[ℂ] (Fin P.rank → ℂ)),
      P.rank = Module.finrank ℂ V ∧
      G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = shephardToddRealization P ∧
      Nat.card G = P.groupOrder ∧
      Nat.card (Subgroup.center G) = P.centerOrder)

/-- **Rank-$4$ Type $A_4$ Separation Theorem**: the range of
`permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)` is a finite nontrivial irreducible complex
reflection group of rank `4` and order `120`, whereas no imprimitive reflection group
`imprimitiveGroupG ℂ (Fin 4) d e` (`1 ≤ d`, `1 ≤ e`) and no rank-`4` primitive label
`P : ShephardToddPrimitive` has order `120`. -/
theorem not_order_120_imprimitive_or_shephardTodd_rank_four :
    let G₅ := (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range
    Module.finrank ℂ (zeroSumHyperplane ℂ (Fin 5)) = 4 ∧
      G₅ ≠ ⊥ ∧
      G₅.IsReflectionGroup ∧
      G₅.linearRepresentation.IsIrreducible ∧
      Nat.card G₅ = 120 ∧
      (∀ d e : ℕ, 1 ≤ d → 1 ≤ e → Nat.card (imprimitiveGroupG ℂ (Fin 4) d e) ≠ 120) ∧
      (∀ P : ShephardToddPrimitive, P.rank = 4 → P.groupOrder ≠ 120) := by
  dsimp only
  have hrank : Module.finrank ℂ (zeroSumHyperplane ℂ (Fin 5)) = 4 :=
    finrank_zeroSumHyperplane_complex (by decide)
  have hcard : Nat.card (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range = 120 := by
    rw [card_range_permZeroSumLinearEquiv 5]
    decide
  have hne_bot : (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcard
    have h1 : Nat.card (⊥ : Subgroup (zeroSumHyperplane ℂ (Fin 5) ≃ₗ[ℂ]
        zeroSumHyperplane ℂ (Fin 5))) = 1 := Subgroup.card_bot
    omega
  refine ⟨hrank, hne_bot, isReflectionGroup_range_permZeroSumLinearEquiv 5,
    isIrreducible_range_permZeroSumLinearEquiv (by decide) (by norm_num), hcard, ?_, ?_⟩
  · intro d e hd he h120
    rw [card_imprimitiveGroupG_complex (by decide) hd he] at h120
    have hfact : (4 : ℕ).factorial = 24 := by decide
    rw [show 4 - 1 = 3 from rfl, hfact] at h120
    have hprod5 : d * (d * e) ^ 3 = 5 := by omega
    have hd_le5 : d ≤ 5 := Nat.le_of_dvd (by decide) ⟨(d * e) ^ 3, hprod5.symm⟩
    interval_cases d <;>
    · have he_le5 : e ≤ 5 := by
        by_contra hgt
        push Not at hgt
        have hge : 6 ≤ e := hgt
        have hpow : 6 ^ 3 ≤ e ^ 3 := Nat.pow_le_pow_left hge 3
        nlinarith
      interval_cases e <;> omega
  · decide

end Classification

section SeparationAndStructure

private lemma det_pow_eq_one_of_mem_closure {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] {k : ℕ} {S : Set (V ≃ₗ[K] V)}
    (hS : ∀ s ∈ S, s.det ^ k = 1) {g : V ≃ₗ[K] V} (hg : g ∈ Subgroup.closure S) :
    g.det ^ k = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => simp
  | mul _ _ _ _ hx hy => rw [map_mul, mul_pow, hx, hy, one_mul]
  | inv _ _ hx => rw [map_inv, inv_pow, hx, inv_one]

private lemma det_eq_one_of_mem_closure {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] {S : Set (V ≃ₗ[K] V)}
    (hS : ∀ s ∈ S, s.det = 1) {g : V ≃ₗ[K] V} (hg : g ∈ Subgroup.closure S) :
    g.det = 1 := by
  simpa using det_pow_eq_one_of_mem_closure (k := 1) (fun s hs ↦ by simpa using hS s hs) hg

private lemma det_modReflection_complex : (modReflection ℂ).det = -1 := by
  have heq : modReflection ℂ = rootReflection (![0, 1] : Fin 2 → ℂ) (-1 : ℂˣ) := by
    refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_
    · simp [inner_fin_apply, Fin.sum_univ_two]
    · simp [inner_fin_apply, Fin.sum_univ_two]; ring
  rw [heq, det_rootReflection (ne_of_apply_ne (· 1) one_ne_zero)]

private lemma det_phaseMatrix_sq : phaseMatrix.det ^ 2 = -1 := by
  rw [← map_pow, phaseMatrix_sq_eq_modReflection, det_modReflection_complex]

private lemma neg_one_ne_one_units : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at hv

private lemma isReflection_conjMulEquiv_iff {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (φ : V ≃ₗ[K] W) (g : V ≃ₗ[K] V) :
    (LinearEquiv.conjMulEquiv φ g).IsReflection ↔ g.IsReflection := by
  have hr : LinearMap.range (LinearMap.id - (LinearEquiv.conjMulEquiv φ g).toLinearMap) =
      (LinearMap.range (LinearMap.id - g.toLinearMap)).map φ.toLinearMap := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.conjMulEquiv_apply, Submodule.mem_map]
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨φ.symm w' - g (φ.symm w'), ⟨φ.symm w', rfl⟩, by simp⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨φ v, by simp⟩
  rw [LinearEquiv.isReflection_iff, LinearEquiv.isReflection_iff, hr,
    LinearEquiv.finrank_map_eq]

private lemma isReflectionGroup_of_map_conjMulEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    {G : Subgroup (V ≃ₗ[K] V)} {H : Subgroup (W ≃ₗ[K] W)} (φ : V ≃ₗ[K] W)
    (hmap : G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = H)
    (hH : H.IsReflectionGroup) : G.IsReflectionGroup := by
  rw [Subgroup.isReflectionGroup_iff]
  refine le_antisymm G.reflectionSubgroup_le fun g hg ↦ ?_
  have hmem : LinearEquiv.conjMulEquiv φ g ∈ H.reflectionSubgroup := by
    rw [hH, ← hmap]; exact Subgroup.mem_map_of_mem _ hg
  have hrefl : H.reflectionSubgroup =
      G.reflectionSubgroup.map (LinearEquiv.conjMulEquiv φ).toMonoidHom := by
    rw [Subgroup.reflectionSubgroup_def, Subgroup.reflectionSubgroup_def, MonoidHom.map_closure]
    congr 1; ext x
    simp only [Set.mem_image, Subgroup.mem_reflections_iff, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    constructor
    · rintro ⟨hxH, hrx⟩
      obtain ⟨y, hyG, hyx⟩ := hmap ▸ hxH
      refine ⟨(LinearEquiv.conjMulEquiv φ).symm x, ⟨?_, ?_⟩,
        (LinearEquiv.conjMulEquiv φ).apply_symm_apply x⟩
      · simpa [← hyx] using hyG
      · rwa [← isReflection_conjMulEquiv_iff φ, (LinearEquiv.conjMulEquiv φ).apply_symm_apply]
    · rintro ⟨y, ⟨hyG, hry⟩, rfl⟩
      exact ⟨hmap ▸ Subgroup.mem_map_of_mem _ hyG, (isReflection_conjMulEquiv_iff φ y).mpr hry⟩
  rw [hrefl, Subgroup.mem_map] at hmem
  rcases hmem with ⟨y, hy, hyx⟩
  exact (LinearEquiv.conjMulEquiv φ).injective hyx ▸ hy

/-- **Rank-$2$ Conjugacy Separation ($G_8$ vs. $G_{13}$)**: `shephardToddRealization .G8` and
`shephardToddRealization .G13` are not $\mathrm{GL}_2(\mathbb{C})$-conjugate, because every element
of `shephardToddRealization .G13` has `g.det ^ 2 = 1` whereas `phaseMatrix` in
`shephardToddRealization .G8` has `phaseMatrix.det ^ 2 = -1`. -/
theorem not_isConjugate_groupG8_groupG13 :
    ¬ ∃ φ : (Fin ShephardToddPrimitive.G8.rank → ℂ) ≃ₗ[ℂ]
        (Fin ShephardToddPrimitive.G13.rank → ℂ),
      (shephardToddRealization .G8).map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
        shephardToddRealization .G13 := by
  rintro ⟨φ, hmap⟩
  have h13 : ∀ g ∈ shephardToddRealization .G13, g.det ^ 2 = 1 := by
    rw [shephardToddRealization_G13]
    change ∀ g ∈ (Subgroup.closure {fourierMatrix, fourierConjZ, phaseMatrix ^ 2} :
        Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))), g.det ^ 2 = 1
    intro g hg
    refine det_pow_eq_one_of_mem_closure (fun s hs ↦ ?_) hg
    rcases hs with rfl | rfl | rfl
    · rw [← map_pow, fourierMatrix_sq, map_one]
    · rw [fourierConjZ_def, map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← map_pow,
        fourierMatrix_sq, map_one]
    · rw [← map_pow, ← pow_mul, phaseMatrix_pow_four, map_one]
  have hmem8 : phaseMatrix ∈ shephardToddRealization .G8 := by
    rw [shephardToddRealization_G8]
    change phaseMatrix ∈ (Subgroup.closure {phaseMatrix, phaseConjF} :
      Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)))
    exact Subgroup.subset_closure (by simp)
  let φ' : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := φ
  have hdet1 : (LinearEquiv.conjMulEquiv φ' phaseMatrix).det ^ 2 = 1 := by
    change ((LinearEquiv.conjMulEquiv φ).toMonoidHom phaseMatrix).det ^ 2 = 1
    exact h13 _ (hmap ▸ Subgroup.mem_map_of_mem (LinearEquiv.conjMulEquiv φ).toMonoidHom hmem8)
  rw [LinearEquiv.det_conjMulEquiv, det_phaseMatrix_sq] at hdet1
  exact neg_one_ne_one_units hdet1

/-- **Rank-$2$ Conjugacy Separation ($G_{10}$ vs. $G_{15}$)**: `shephardToddRealization .G10` and
`shephardToddRealization .G15` are not $\mathrm{GL}_2(\mathbb{C})$-conjugate, because every element
of `shephardToddRealization .G15` has `g.det ^ 6 = 1` whereas `phaseMatrix` in
`shephardToddRealization .G10` has `phaseMatrix.det ^ 6 = -1`. -/
theorem not_isConjugate_groupG10_groupG15 :
    ¬ ∃ φ : (Fin ShephardToddPrimitive.G10.rank → ℂ) ≃ₗ[ℂ]
        (Fin ShephardToddPrimitive.G15.rank → ℂ),
      (shephardToddRealization .G10).map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
        (shephardToddRealization .G15) := by
  rintro ⟨φ, hmap⟩
  have h15 : ∀ g ∈ shephardToddRealization .G15, g.det ^ 6 = 1 := by
    rw [shephardToddRealization_G15]
    change ∀ g ∈ (Subgroup.closure {fourierMatrix, phaseMatrix ^ 2, zaunerMatrix} :
        Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))), g.det ^ 6 = 1
    intro g hg
    refine det_pow_eq_one_of_mem_closure (fun s hs ↦ ?_) hg
    rcases hs with rfl | rfl | rfl
    · rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, ← map_pow, fourierMatrix_sq, map_one, one_pow]
    · rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, ← map_pow, ← pow_mul,
        phaseMatrix_pow_four, map_one, one_pow]
    · rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, ← map_pow, zaunerMatrix_cubed, map_one, one_pow]
  have hmem10 : phaseMatrix ∈ shephardToddRealization .G10 := by
    rw [shephardToddRealization_G10]
    change phaseMatrix ∈ (Subgroup.closure {phaseMatrix, zaunerMatrix} :
      Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)))
    exact Subgroup.subset_closure (by simp)
  let φ' : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := φ
  have hdet1 : (LinearEquiv.conjMulEquiv φ' phaseMatrix).det ^ 6 = 1 := by
    change ((LinearEquiv.conjMulEquiv φ).toMonoidHom phaseMatrix).det ^ 6 = 1
    exact h15 _ (hmap ▸ Subgroup.mem_map_of_mem (LinearEquiv.conjMulEquiv φ).toMonoidHom hmem10)
  rw [LinearEquiv.det_conjMulEquiv, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, det_phaseMatrix_sq,
    show (-1 : ℂˣ) ^ 3 = -1 from Units.ext (by norm_num)] at hdet1
  exact neg_one_ne_one_units hdet1

private noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private noncomputable def g4A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := zaunerMatrix * zaunerConjS⁻¹

private noncomputable def g4B : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := zaunerConjS⁻¹ * zaunerMatrix

private def g4NegOne : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1)

private noncomputable def g4Q8 : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :=
  Subgroup.closure {g4A, g4B}

private lemma zaunerConjS_apply_zero (v : Fin 2 → ℂ) :
    zaunerConjS v 0 = zaunerMatrix (shiftReflection ℂ v) 1 := by
  simp [zaunerConjS_def, mul_apply_eq_comp]

private lemma zaunerConjS_apply_one (v : Fin 2 → ℂ) :
    zaunerConjS v 1 = zaunerMatrix (shiftReflection ℂ v) 0 := by
  simp [zaunerConjS_def, mul_apply_eq_comp]

private lemma g4A_eq_monomial :
    g4A = monomialLinearEquiv ![(1 : ℂˣ), (-1 : ℂˣ)] (Equiv.swap 0 1) := by
  rw [g4A, mul_inv_eq_iff_eq_mul]
  refine (LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_).symm
  · simp [mul_apply_eq_comp, Equiv.Perm.inv_def, zaunerConjS_apply_one,
      zaunerMatrix_apply_zero]; ring
  · simp [mul_apply_eq_comp, Equiv.Perm.inv_def, zaunerConjS_apply_zero,
      zaunerMatrix_apply_one]; ring

private lemma g4B_eq_diag : g4B = diagLinearEquiv ![-iUnit, iUnit] := by
  rw [g4B, inv_mul_eq_iff_eq_mul]
  refine (LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_).symm
  · simp only [mul_apply_eq_comp, zaunerConjS_apply_zero, diagLinearEquiv_apply,
      shiftReflection_apply_zero, shiftReflection_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_neg, iUnit, Units.val_mk0, zaunerMatrix_apply_zero,
      zaunerMatrix_apply_one]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [mul_apply_eq_comp, zaunerConjS_apply_one, diagLinearEquiv_apply,
      shiftReflection_apply_zero, shiftReflection_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_neg, iUnit, Units.val_mk0, zaunerMatrix_apply_zero,
      zaunerMatrix_apply_one]
    ring_nf; rw [Complex.I_sq]; ring

private lemma g4A_apply_zero (v : Fin 2 → ℂ) : g4A v 0 = v 1 := by
  rw [g4A_eq_monomial, monomialLinearEquiv_apply]; simp [Equiv.Perm.inv_def]

private lemma g4A_apply_one (v : Fin 2 → ℂ) : g4A v 1 = -v 0 := by
  rw [g4A_eq_monomial, monomialLinearEquiv_apply]; simp [Equiv.Perm.inv_def]

private lemma g4B_apply_zero (v : Fin 2 → ℂ) : g4B v 0 = -Complex.I * v 0 := by
  rw [g4B_eq_diag, diagLinearEquiv_apply]; simp [iUnit]

private lemma g4B_apply_one (v : Fin 2 → ℂ) : g4B v 1 = Complex.I * v 1 := by
  rw [g4B_eq_diag, diagLinearEquiv_apply]; simp [iUnit]

private lemma g4NegOne_apply (v : Fin 2 → ℂ) : g4NegOne v = (-1 : ℂ) • v := rfl

private lemma g4NegOne_comm (g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) : Commute g4NegOne g :=
  commute_scalarLinearEquiv (-1) g

private lemma g4A_sq : g4A ^ 2 = g4NegOne := by
  rw [sq]; refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
    simp [mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, g4NegOne_apply]

private lemma g4B_sq : g4B ^ 2 = g4NegOne := by
  rw [sq]; refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_
  · simp [mul_apply_eq_comp, g4B_apply_zero, g4NegOne_apply]; ring_nf; rw [Complex.I_sq]; ring
  · simp [mul_apply_eq_comp, g4B_apply_one, g4NegOne_apply]; ring_nf; rw [Complex.I_sq]; ring

private lemma g4NegOne_sq : g4NegOne ^ 2 = 1 := by rw [g4NegOne, ← map_pow]; norm_num

private lemma g4NegOne_ne_one : g4NegOne ≠ 1 := fun h ↦ by
  have h0 := congr_fun (LinearEquiv.congr_fun h ![1, 0]) 0
  simp [g4NegOne_apply] at h0; norm_num at h0

private lemma g4A_mul_g4B : g4A * g4B = g4NegOne * (g4B * g4A) := by
  refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
    simp [mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, g4B_apply_zero, g4B_apply_one,
      g4NegOne_apply]

private lemma g4B_mul_g4A : g4B * g4A = g4NegOne * (g4A * g4B) := by
  rw [g4A_mul_g4B, ← mul_assoc, ← sq, g4NegOne_sq, one_mul]

private lemma g4AB_sq : (g4A * g4B) ^ 2 = g4NegOne := by
  calc (g4A * g4B) ^ 2 = g4A * (g4NegOne * (g4A * g4B)) * g4B := by
        rw [sq, mul_assoc g4A g4B, ← mul_assoc g4B g4A, g4B_mul_g4A]; group
    _ = g4NegOne * (g4A ^ 2 * g4B ^ 2) := by
        rw [← mul_assoc g4A g4NegOne, (g4NegOne_comm g4A).symm.eq, sq, sq]; group
    _ = g4NegOne := by rw [g4A_sq, g4B_sq, ← sq, g4NegOne_sq, mul_one]

private lemma zaunerMatrix_conj_g4B : zaunerMatrix * g4B * zaunerMatrix⁻¹ = g4A := by
  rw [mul_inv_eq_iff_eq_mul]; refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
    · simp only [mul_apply_eq_comp, g4B_apply_zero, g4B_apply_one, g4A_apply_zero, g4A_apply_one,
        zaunerMatrix_apply_zero, zaunerMatrix_apply_one]
      ring_nf; rw [Complex.I_sq]; ring

private lemma zaunerMatrix_conj_g4A :
    zaunerMatrix * g4A * zaunerMatrix⁻¹ = g4NegOne * (g4A * g4B) := by
  rw [mul_inv_eq_iff_eq_mul]; refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
    · simp only [mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, g4B_apply_zero, g4B_apply_one,
        g4NegOne_apply, Pi.smul_apply, smul_eq_mul, zaunerMatrix_apply_zero,
        zaunerMatrix_apply_one]
      ring_nf; rw [Complex.I_sq]; ring

private lemma zaunerConjS_eq : zaunerConjS = zaunerMatrix * (g4NegOne * g4B) := by
  have hAinv : g4A⁻¹ = g4NegOne * g4A := inv_eq_of_mul_eq_one_right <| by
    rw [← mul_assoc, (g4NegOne_comm g4A).symm.eq, mul_assoc, ← sq, g4A_sq, ← sq, g4NegOne_sq]
  have hz : zaunerConjS = g4A⁻¹ * zaunerMatrix := by
    rw [g4A, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hcomm : g4A * zaunerMatrix = zaunerMatrix * g4B := by
    simpa [mul_assoc] using (mul_inv_eq_iff_eq_mul.mp zaunerMatrix_conj_g4B).symm
  calc zaunerConjS = g4NegOne * (zaunerMatrix * g4B) := by rw [hz, hAinv, mul_assoc, hcomm]
    _ = zaunerMatrix * (g4NegOne * g4B) := by
          rw [← mul_assoc, (g4NegOne_comm zaunerMatrix).eq, mul_assoc]

private lemma orderOf_det_zaunerMatrix : orderOf zaunerMatrix.det = 3 :=
  (orderOf_det_of_isUnitary_of_isReflection isUnitary_zaunerMatrix
    isReflection_zaunerMatrix).trans orderOf_zaunerMatrix

private lemma det_g4A : g4A.det = 1 := by
  rw [g4A_eq_monomial, det_monomialLinearEquiv]; simp [Fin.prod_univ_two]

private lemma det_g4B : g4B.det = 1 := by
  rw [g4B_eq_diag, det_diagLinearEquiv]; apply Units.ext; simp [Fin.prod_univ_two, iUnit]

private lemma det_g4NegOne : g4NegOne.det = 1 := by
  rw [g4NegOne, det_scalarLinearEquiv, Module.finrank_fin_fun]; norm_num

private noncomputable def q8Word (s a b : Bool) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (if s then g4NegOne else 1) * (if a then g4A else 1) * (if b then g4B else 1)

private lemma g4NegOne_mem_g4Q8 : g4NegOne ∈ g4Q8 := by
  rw [← g4A_sq, sq]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

private lemma q8Word_mem_g4Q8 (s a b : Bool) : q8Word s a b ∈ g4Q8 := by
  have hA : g4A ∈ g4Q8 := Subgroup.subset_closure (by simp)
  have hB : g4B ∈ g4Q8 := Subgroup.subset_closure (by simp)
  cases s <;> cases a <;> cases b <;>
    simp [q8Word, g4Q8.one_mem, g4NegOne_mem_g4Q8, hA, hB, g4Q8.mul_mem]

private lemma q8Word_pow_four (s a b : Bool) : q8Word s a b ^ 4 = 1 := by
  have hc : Commute (if s then g4NegOne else 1)
      ((if a then g4A else 1) * (if b then g4B else 1)) := by
    cases s; · simp
    exact g4NegOne_comm _
  rw [q8Word, mul_assoc, hc.mul_pow]
  have hpow4 : ∀ x : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), x ^ 2 = g4NegOne → x ^ 4 = 1 := fun x hx ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hx, g4NegOne_sq]
  have hs : (if s then g4NegOne else 1) ^ 4 = 1 := by
    cases s; · simp
    simp only [ite_true, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, g4NegOne_sq, one_pow]
  have hab : ((if a then g4A else 1) * (if b then g4B else 1)) ^ 4 = 1 := by
    cases a <;> cases b
    exacts [one_pow 4, by simpa using hpow4 _ g4B_sq, by simpa using hpow4 _ g4A_sq,
      by simpa using hpow4 _ g4AB_sq]
  rw [hs, hab, one_mul]

private lemma g4NegOne_mul_q8Word (s a b : Bool) :
    g4NegOne * q8Word s a b = q8Word (!s) a b := by
  cases s <;> simp [q8Word, ← mul_assoc, ← sq, g4NegOne_sq]

private lemma q8Word_mul_g4B (s a b : Bool) :
    q8Word s a b * g4B = q8Word (xor s b) a (!b) := by
  cases b
  · simp [q8Word]
  · simp only [q8Word, Bool.bne_true, Bool.not_true, ite_true, mul_assoc,
      ← sq, g4B_sq, (g4NegOne_comm (if a then g4A else 1)).symm.eq]
    cases s
    · simp
    · simp [← mul_assoc, ← sq, g4NegOne_sq]

private lemma q8Word_mul_g4A (s a b : Bool) :
    ∃ s' a' b', q8Word s a b * g4A = q8Word s' a' b' := by
  cases a <;> cases b
  · exact ⟨s, true, false, by simp [q8Word]⟩
  · refine ⟨!s, true, true, ?_⟩
    cases s
    · simp [q8Word, mul_assoc, g4B_mul_g4A]
    · simp only [Bool.not_true, Bool.false_eq_true, q8Word, ite_true, ite_false, one_mul, mul_one,
        mul_assoc, g4B_mul_g4A]
      rw [← mul_assoc, ← sq, g4NegOne_sq, one_mul]
  · refine ⟨!s, false, false, ?_⟩
    cases s
    · simp [q8Word, ← sq, g4A_sq]
    · simp [q8Word, mul_assoc, ← sq, g4A_sq, g4NegOne_sq]
  · refine ⟨s, false, true, ?_⟩
    have hcalc : (g4A * g4B) * g4A = g4B := by
      calc (g4A * g4B) * g4A = g4A * (g4NegOne * (g4A * g4B)) := by rw [mul_assoc, g4B_mul_g4A]
        _ = (g4NegOne * g4A ^ 2) * g4B := by
              rw [← mul_assoc, ← mul_assoc, (g4NegOne_comm g4A).symm.eq]; simp [sq, mul_assoc]
        _ = g4B := by rw [g4A_sq, ← sq, g4NegOne_sq, one_mul]
    cases s <;> simp [q8Word, mul_assoc, hcalc]

private lemma q8Word_mul (s₁ a₁ b₁ s₂ a₂ b₂ : Bool) :
    ∃ s a b, q8Word s₁ a₁ b₁ * q8Word s₂ a₂ b₂ = q8Word s a b := by
  obtain ⟨s', a', b', h1⟩ :
      ∃ s' a' b', q8Word s₁ a₁ b₁ * (if s₂ then g4NegOne else 1) = q8Word s' a' b' := by
    cases s₂
    exacts [⟨s₁, a₁, b₁, by simp⟩,
      ⟨!s₁, a₁, b₁, by simp only [ite_true]; rw [(g4NegOne_comm _).symm.eq, g4NegOne_mul_q8Word]⟩]
  obtain ⟨s'', a'', b'', h2⟩ :
      ∃ s'' a'' b'', q8Word s' a' b' * (if a₂ then g4A else 1) = q8Word s'' a'' b'' := by
    cases a₂
    exacts [⟨s', a', b', by simp⟩, by simp only [ite_true]; exact q8Word_mul_g4A s' a' b']
  obtain ⟨s''', a''', b''', h3⟩ :
      ∃ s''' a''' b''', q8Word s'' a'' b'' * (if b₂ then g4B else 1) = q8Word s''' a''' b''' := by
    cases b₂
    exacts [⟨s'', a'', b'', by simp⟩,
      by simp only [ite_true]; exact ⟨_, _, _, q8Word_mul_g4B s'' a'' b''⟩]
  exact ⟨s''', a''', b''', by
    nth_rw 2 [q8Word]
    rw [← mul_assoc _ _ (if b₂ then g4B else 1), ← mul_assoc (q8Word s₁ a₁ b₁), h1, h2, h3]⟩

private lemma mem_g4Q8_iff {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} :
    g ∈ g4Q8 ↔ ∃ s a b : Bool, g = q8Word s a b := by
  refine ⟨fun hg ↦ ?_, fun ⟨s, a, b, h⟩ ↦ h ▸ q8Word_mem_g4Q8 s a b⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl
                exacts [⟨false, true, false, by simp [q8Word]⟩,
                  ⟨false, false, true, by simp [q8Word]⟩]
  | one => exact ⟨false, false, false, by simp [q8Word]⟩
  | mul x y _ _ hx hy =>
      rcases hx with ⟨s₁, a₁, b₁, rfl⟩; rcases hy with ⟨s₂, a₂, b₂, rfl⟩
      exact q8Word_mul s₁ a₁ b₁ s₂ a₂ b₂
  | inv x _ hx =>
      rcases hx with ⟨s, a, b, rfl⟩
      have hinv : (q8Word s a b)⁻¹ = q8Word s a b * (q8Word s a b * q8Word s a b) :=
        inv_eq_of_mul_eq_one_right (by simpa [pow_succ, mul_assoc] using q8Word_pow_four s a b)
      obtain ⟨s', a', b', h2⟩ := q8Word_mul s a b s a b
      obtain ⟨s'', a'', b'', h3⟩ := q8Word_mul s a b s' a' b'
      exact ⟨s'', a'', b'', hinv.trans (by rw [h2, h3])⟩

private lemma det_eq_one_of_mem_g4Q8 {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ g4Q8) : g.det = 1 :=
  det_eq_one_of_mem_closure (fun s hs ↦ by rcases hs with rfl | rfl <;> simp [det_g4A, det_g4B])
    hg

private lemma pow_four_eq_one_of_mem_g4Q8 {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ g4Q8) : g ^ 4 = 1 := by
  rcases mem_g4Q8_iff.mp hg with ⟨s, a, b, rfl⟩; exact q8Word_pow_four s a b

private lemma q8Word_injective :
    Function.Injective (fun t : Bool × Bool × Bool ↦ q8Word t.1 t.2.1 t.2.2) := by
  rintro ⟨s₁, a₁, b₁⟩ ⟨s₂, a₂, b₂⟩ h; dsimp only at h
  have ha_iff : ∀ s a b, (q8Word s a b ![1, 0] 1 = 0 ↔ a = false) := fun s a b ↦ by
    cases s <;> cases a <;> cases b <;>
      simp [q8Word, mul_apply_eq_comp, g4A_apply_one, g4B_apply_zero, g4B_apply_one,
        g4NegOne_apply, Complex.I_ne_zero]
  have hb_iff : ∀ s a b, (Complex.im (q8Word s a b ![1, 0] 0) = 0 ∧
      Complex.im (q8Word s a b ![1, 0] 1) = 0 ↔ b = false) := fun s a b ↦ by
    cases s <;> cases a <;> cases b <;>
      simp [q8Word, mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, g4B_apply_zero,
        g4B_apply_one, g4NegOne_apply]
  have ha : a₁ = a₂ := by
    simpa [ha_iff] using congr_arg (fun g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ↦ g ![1, 0] 1 = 0) h
  have hb : b₁ = b₂ := by
    simpa [hb_iff] using congr_arg (fun g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ↦
      Complex.im (g ![1, 0] 0) = 0 ∧ Complex.im (g ![1, 0] 1) = 0) h
  subst ha hb
  have hneq : q8Word true a₁ b₁ ≠ q8Word false a₁ b₁ := fun htf ↦ g4NegOne_ne_one <| by
    have h' : q8Word true a₁ b₁ = g4NegOne * q8Word false a₁ b₁ := by
      simpa using (g4NegOne_mul_q8Word false a₁ b₁).symm
    exact mul_eq_right.mp (htf.symm.trans h').symm
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    exacts [rfl, False.elim (hneq h.symm), False.elim (hneq h), rfl]
  subst hs; rfl

private lemma finite_g4Q8 : Finite g4Q8 :=
  Finite.of_surjective
    (fun t : Bool × Bool × Bool ↦
      (⟨q8Word t.1 t.2.1 t.2.2, q8Word_mem_g4Q8 t.1 t.2.1 t.2.2⟩ : g4Q8))
    fun ⟨_, hg⟩ ↦ let ⟨s, a, b, h⟩ := mem_g4Q8_iff.mp hg; ⟨(s, a, b), Subtype.ext h.symm⟩

private lemma card_g4Q8 : Nat.card g4Q8 = 8 := by
  let f : Bool × Bool × Bool → g4Q8 :=
    fun t ↦ ⟨q8Word t.1 t.2.1 t.2.2, q8Word_mem_g4Q8 t.1 t.2.1 t.2.2⟩
  have hbij : Function.Bijective f := ⟨fun _ _ h ↦ q8Word_injective (congrArg Subtype.val h),
    fun ⟨_, hg⟩ ↦ let ⟨s, a, b, h⟩ := mem_g4Q8_iff.mp hg; ⟨(s, a, b), Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]; decide

private lemma isIrreducible_of_eq_bot_or_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {G : Subgroup (V ≃ₗ[ℂ] V)}
    (h : ∀ S : Subrepresentation G.linearRepresentation, S = ⊥ ∨ S = ⊤) :
    G.linearRepresentation.IsIrreducible :=
  { exists_pair_ne := ⟨⊥, ⊤, fun hbt ↦
      bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule hbt)⟩
    eq_bot_or_eq_top := h }

private lemma isIrreducible_g4Q8 : g4Q8.linearRepresentation.IsIrreducible := by
  have : Nontrivial (Fin 2 → ℂ) := inferInstance
  refine isIrreducible_of_eq_bot_or_eq_top fun S ↦ ?_
  set W := S.toSubmodule
  have hle : Module.finrank ℂ W ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  interval_cases hfin : Module.finrank ℂ W
  · left; exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp hfin)
  · exfalso
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega)
    have hspan : ℂ ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v W).mpr hvW) (by rw [finrank_span_singleton hv0, hfin])
    have hgA_mem : g4A v ∈ ℂ ∙ v := by
      rw [hspan]; exact S.apply_mem_toSubmodule ⟨g4A, Subgroup.subset_closure (by simp)⟩ hvW
    have hgB_mem : g4B v ∈ ℂ ∙ v := by
      rw [hspan]; exact S.apply_mem_toSubmodule ⟨g4B, Subgroup.subset_closure (by simp)⟩ hvW
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hgA_mem
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hgB_mem
    have hsq : ∀ (g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (c : ℂ),
        g ^ 2 = g4NegOne → g v = c • v → c ^ 2 = -1 := fun g c hgsq hgv ↦ by
      have h1 : (g ^ 2) v = g4NegOne v := by rw [hgsq]
      rw [sq, mul_apply_eq_comp, hgv, map_smul, hgv, smul_smul, g4NegOne_apply] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, sq, h1, sub_self] : (c ^ 2 - (-1 : ℂ)) • v = 0)).resolve_right hv0)
    have hα2 := hsq g4A α g4A_sq hα.symm; have hβ2 := hsq g4B β g4B_sq hβ.symm
    have h1 := LinearEquiv.congr_fun g4A_mul_g4B v
    rw [mul_apply_eq_comp, hβ.symm, map_smul, hα.symm, smul_smul, mul_apply_eq_comp,
      mul_apply_eq_comp, hα.symm, map_smul, hβ.symm, map_smul, g4NegOne_apply, smul_smul,
      smul_smul, mul_comm β α] at h1
    have h2 : (2 * (α * β)) • v = 0 := by
      have h0 : (α * β) • v - (-(α * β)) • v = 0 := sub_eq_zero.mpr (by simpa [neg_mul] using h1)
      rwa [← sub_smul, sub_neg_eq_add, ← two_mul] at h0
    have hαβ := (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)).resolve_left two_ne_zero
    rcases mul_eq_zero.mp hαβ with rfl | rfl
    · norm_num at hα2
    · norm_num at hβ2
  · right; exact Subrepresentation.toSubmodule_injective
      (show W = (⊤ : Submodule ℂ (Fin 2 → ℂ)) from
        Submodule.eq_of_le_of_finrank_eq le_top (by rw [hfin, finrank_top, Module.finrank_fin_fun]))

private lemma mem_zpowers_zaunerMatrix_iff {z : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} :
    z ∈ Subgroup.zpowers zaunerMatrix ↔ z = 1 ∨ z = zaunerMatrix ∨ z = zaunerMatrix ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h3 : zaunerMatrix ^ (3 : ℤ) = 1 := by exact_mod_cast zaunerMatrix_cubed
    have hk3 : 3 * (k / 3) + k % 3 = k := by omega
    have hk : zaunerMatrix ^ k = zaunerMatrix ^ (k % 3) := by
      conv_lhs => rw [← hk3, zpow_add, zpow_mul, h3, one_zpow, one_mul]
    dsimp only; rw [hk]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · left; rw [h0, zpow_zero]
    · right; left; rw [h1, zpow_one]
    · right; right; rw [h2]; norm_num
  · rintro (rfl | rfl | rfl)
    exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _,
      Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2]

private lemma zaunerMatrix_conj_mem_g4Q8 {q : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hq : q ∈ g4Q8) :
    zaunerMatrix * q * zaunerMatrix⁻¹ ∈ g4Q8 := by
  induction hq using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with rfl | rfl
      · rw [zaunerMatrix_conj_g4A]
        exact g4Q8.mul_mem g4NegOne_mem_g4Q8
          (g4Q8.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · rw [zaunerMatrix_conj_g4B]; exact Subgroup.subset_closure (by simp)
  | one => simp [g4Q8.one_mem]
  | mul x y _ _ hx hy =>
      rw [show zaunerMatrix * (x * y) * zaunerMatrix⁻¹ =
        (zaunerMatrix * x * zaunerMatrix⁻¹) * (zaunerMatrix * y * zaunerMatrix⁻¹) by group]
      exact g4Q8.mul_mem hx hy
  | inv x _ hx =>
      rw [show zaunerMatrix * x⁻¹ * zaunerMatrix⁻¹ = (zaunerMatrix * x * zaunerMatrix⁻¹)⁻¹ by group]
      exact g4Q8.inv_mem hx

private lemma zpowers_zaunerMatrix_conj_mem_g4Q8 {z q : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hz : z ∈ Subgroup.zpowers zaunerMatrix) (hq : q ∈ g4Q8) :
    z * q * z⁻¹ ∈ g4Q8 := by
  rcases mem_zpowers_zaunerMatrix_iff.mp hz with rfl | rfl | rfl
  · simpa using hq
  · exact zaunerMatrix_conj_mem_g4Q8 hq
  · rw [show zaunerMatrix ^ 2 * q * (zaunerMatrix ^ 2)⁻¹ =
      zaunerMatrix * (zaunerMatrix * q * zaunerMatrix⁻¹) * zaunerMatrix⁻¹ by
        rw [sq, mul_inv_rev]; group]
    exact zaunerMatrix_conj_mem_g4Q8 (zaunerMatrix_conj_mem_g4Q8 hq)

private noncomputable def g4Group : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :=
  Subgroup.closure {zaunerMatrix, zaunerConjS}

private lemma g4Group_eq_sup : g4Group = g4Q8 ⊔ Subgroup.zpowers zaunerMatrix := by
  refine le_antisymm ?_ ?_
  · rw [g4Group, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · rw [zaunerConjS_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        (Subgroup.mem_sup_left (g4Q8.mul_mem g4NegOne_mem_g4Q8 (Subgroup.subset_closure (by simp))))
  · refine sup_le ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
    rw [g4Q8, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))

private lemma eq_one_of_mem_zpowers_zaunerMatrix_of_det {z : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hz : z ∈ Subgroup.zpowers zaunerMatrix) (hdet : z.det = 1) : z = 1 := by
  rcases mem_zpowers_zaunerMatrix_iff.mp hz with rfl | rfl | rfl
  · rfl
  · exfalso; have h1 := orderOf_det_zaunerMatrix; rw [hdet, orderOf_one] at h1; omega
  · exfalso; have hdvd : orderOf zaunerMatrix.det ∣ 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow]; exact hdet)
    rw [orderOf_det_zaunerMatrix] at hdvd; omega

private lemma g4Q8_inf_zpowers_zaunerMatrix : g4Q8 ⊓ Subgroup.zpowers zaunerMatrix = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro x ⟨hx1, hx2⟩
  exact eq_one_of_mem_zpowers_zaunerMatrix_of_det hx2 (det_eq_one_of_mem_g4Q8 hx1)

private noncomputable def g4ProdSubgroup : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  carrier := {g | ∃ q ∈ g4Q8, ∃ z ∈ Subgroup.zpowers zaunerMatrix, g = q * z}
  one_mem' := ⟨1, g4Q8.one_mem, 1, Subgroup.one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨q₁, hq₁, z₁, hz₁, rfl⟩ ⟨q₂, hq₂, z₂, hz₂, rfl⟩
    exact ⟨q₁ * (z₁ * q₂ * z₁⁻¹), g4Q8.mul_mem hq₁ (zpowers_zaunerMatrix_conj_mem_g4Q8 hz₁ hq₂),
      z₁ * z₂, Subgroup.mul_mem _ hz₁ hz₂, by group⟩
  inv_mem' := by
    rintro _ ⟨q, hq, z, hz, rfl⟩
    have hconj : z⁻¹ * q⁻¹ * z ∈ g4Q8 := by
      simpa only [inv_inv] using
        zpowers_zaunerMatrix_conj_mem_g4Q8 (Subgroup.inv_mem _ hz) (g4Q8.inv_mem hq)
    exact ⟨z⁻¹ * q⁻¹ * z, hconj, z⁻¹, Subgroup.inv_mem _ hz, by group⟩

private lemma mem_g4Group_iff {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} :
    g ∈ g4Group ↔ ∃ q ∈ g4Q8, ∃ z ∈ Subgroup.zpowers zaunerMatrix, g = q * z :=
  ⟨fun hg ↦ (show g4Group ≤ g4ProdSubgroup by
    rw [g4Group_eq_sup]; exact sup_le (fun q hq ↦ ⟨q, hq, 1, Subgroup.one_mem _, by simp⟩)
      (fun z hz ↦ ⟨1, g4Q8.one_mem, z, hz, by simp⟩)) hg,
   fun ⟨q, hq, z, hz, h⟩ ↦ h ▸ g4Group_eq_sup ▸
     Subgroup.mul_mem _ (Subgroup.mem_sup_left hq) (Subgroup.mem_sup_right hz)⟩

private lemma card_zpowers_zaunerMatrix : Nat.card (Subgroup.zpowers zaunerMatrix) = 3 := by
  rw [Nat.card_zpowers, orderOf_zaunerMatrix]

private noncomputable def g4ProdEquiv : g4Q8 × Subgroup.zpowers zaunerMatrix ≃ g4Group :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 * p.2.1, mem_g4Group_iff.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩)
    ⟨fun ⟨⟨q₁, hq₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨q₂, hq₂⟩, ⟨z₂, hz₂⟩⟩ h ↦ by
      have heq : q₁ * z₁ = q₂ * z₂ := congrArg Subtype.val h
      have hcross : q₂⁻¹ * q₁ = z₂ * z₁⁻¹ := by
        calc q₂⁻¹ * q₁ = q₂⁻¹ * (q₁ * z₁) * z₁⁻¹ := by group
          _ = q₂⁻¹ * (q₂ * z₂) * z₁⁻¹ := by rw [heq]
          _ = z₂ * z₁⁻¹ := by group
      have hmem : q₂⁻¹ * q₁ ∈ g4Q8 ⊓ Subgroup.zpowers zaunerMatrix :=
        ⟨g4Q8.mul_mem (g4Q8.inv_mem hq₂) hq₁,
          hcross ▸ Subgroup.mul_mem _ hz₂ (Subgroup.inv_mem _ hz₁)⟩
      rw [g4Q8_inf_zpowers_zaunerMatrix, Subgroup.mem_bot] at hmem
      have hq : q₁ = q₂ := by simpa [mul_assoc] using congrArg (q₂ * ·) hmem
      have hz : z₁ = z₂ := by rw [hmem] at hcross; exact (mul_inv_eq_one.mp hcross.symm).symm
      ext <;> simp [hq, hz],
     fun ⟨_, hg⟩ ↦ let ⟨q, hq, z, hz, h⟩ := mem_g4Group_iff.mp hg
       ⟨(⟨q, hq⟩, ⟨z, hz⟩), Subtype.ext h.symm⟩⟩

/-- Finiteness of the canonical realization `shephardToddRealization .G4`. -/
theorem finite_realization_G4 : Finite (shephardToddRealization .G4) := by
  rw [shephardToddRealization_G4]
  have _ : Finite g4Q8 := finite_g4Q8
  have _ : Finite (Subgroup.zpowers zaunerMatrix) :=
    Nat.finite_of_card_ne_zero (by rw [card_zpowers_zaunerMatrix]; decide)
  exact Finite.of_equiv _ g4ProdEquiv

/-- Exact order `Nat.card (shephardToddRealization .G4) = 24`. -/
theorem card_realization_G4 : Nat.card (shephardToddRealization .G4) = 24 := by
  rw [shephardToddRealization_G4]
  change Nat.card g4Group = 24
  rw [← Nat.card_congr g4ProdEquiv, Nat.card_prod, card_g4Q8, card_zpowers_zaunerMatrix]

private lemma zaunerMatrix_e0_ne_zero :
    zaunerMatrix ![1, 0] 0 ≠ 0 ∧ zaunerMatrix ![1, 0] 1 ≠ 0 := by
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [zaunerMatrix_apply_zero] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
    have hre := congrArg Complex.re h; simp [cSqrt3_def] at hre; linarith
  · rw [zaunerMatrix_apply_one] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h
    have him := congrArg Complex.im h; simp [cSqrt3_def] at him; linarith

private lemma q8_e0_zero_or_one_eq_zero {p : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hp : p ∈ g4Q8) : p ![1, 0] 0 = 0 ∨ p ![1, 0] 1 = 0 := by
  rcases mem_g4Q8_iff.mp hp with ⟨s, a, b, rfl⟩
  cases s <;> cases a <;> cases b <;>
    simp [q8Word, mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, g4B_apply_zero,
      g4B_apply_one, g4NegOne_apply]

private lemma not_zaunerMatrix_eq_smul_q8 {c : ℂˣ} {p : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hp : p ∈ g4Q8) (hZ : zaunerMatrix = scalarLinearEquiv ℂ (Fin 2 → ℂ) c * p) : False := by
  rcases q8_e0_zero_or_one_eq_zero hp with h0 | h1
  · apply zaunerMatrix_e0_ne_zero.1
    rw [hZ, scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  · apply zaunerMatrix_e0_ne_zero.2
    rw [hZ, scalarLinearEquiv_mul_apply, Pi.smul_apply, smul_eq_mul, h1, mul_zero]

private lemma eq_scalar_of_commute_g4A_g4B {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : g * g4A = g4A * g) (hB : g * g4B = g4B * g) :
    ∃ c : ℂˣ, g = scalarLinearEquiv ℂ (Fin 2 → ℂ) c := by
  have hB1 : g ![1, 0] 1 = 0 := by
    have h1 := congr_fun (LinearEquiv.congr_fun hB ![1, 0]) 1
    have hgB : g4B ![1, 0] = (-Complex.I) • ![1, 0] :=
      fin2_ext (by rw [g4B_apply_zero]; simp) (by rw [g4B_apply_one]; simp)
    rw [mul_apply_eq_comp, hgB, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_apply_eq_comp, g4B_apply_one] at h1
    exact (mul_eq_zero.mp (by linear_combination -h1 : (2 * Complex.I) * g ![1, 0] 1 =
      0)).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hA1 : g ![0, 1] 0 = 0 ∧ g ![0, 1] 1 = g ![1, 0] 0 := by
    have h1 := LinearEquiv.congr_fun hA ![1, 0]
    have hgA : g4A ![1, 0] = (-1 : ℂ) • ![0, 1] :=
      fin2_ext (by rw [g4A_apply_zero]; simp) (by rw [g4A_apply_one]; simp)
    rw [mul_apply_eq_comp, hgA, map_smul] at h1
    have h0' := congr_fun h1 0; have h1' := congr_fun h1 1
    simp only [mul_apply_eq_comp, g4A_apply_zero, g4A_apply_one, Pi.smul_apply, smul_eq_mul,
      hB1] at h0' h1'
    exact ⟨by linear_combination -h0', by linear_combination -h1'⟩
  set c0 : ℂ := g ![1, 0] 0
  have hgv : ∀ v : Fin 2 → ℂ, g v = c0 • v := fun v ↦ by
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℂ) + v 1 • ![0, 1] := fin2_ext (by simp) (by simp)
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    refine fin2_ext ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA1.1, mul_zero, add_zero, c0]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB1, mul_zero, zero_add, hA1.2,
        c0]; ring
  have hc0 : c0 ≠ 0 := fun h0 ↦
    one_ne_zero (congr_fun (g.injective ((by rw [hgv, h0, zero_smul] : g ![1, 0] = 0).trans
      (map_zero g).symm)) 0)
  exact ⟨Units.mk0 c0 hc0, LinearEquiv.ext fun v ↦ by rw [hgv, scalarLinearEquiv_apply]; rfl⟩

private lemma eq_one_or_g4NegOne_of_mem_center_g4Group {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hg : g ∈ g4Group) (hcent : ⟨g, hg⟩ ∈ Subgroup.center g4Group) : g = 1 ∨ g = g4NegOne := by
  have hg4Q8_le : g4Q8 ≤ g4Group := g4Group_eq_sup ▸ le_sup_left
  have hcomm : ∀ x ∈ g4Group, g * x = x * g := fun x hx ↦
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp hcent) ⟨x, hx⟩).symm
  obtain ⟨c, rfl⟩ := eq_scalar_of_commute_g4A_g4B
    (hcomm g4A (hg4Q8_le (Subgroup.subset_closure (by simp))))
    (hcomm g4B (hg4Q8_le (Subgroup.subset_closure (by simp))))
  have hcontra : ∀ (c' : ℂˣ) {q' : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)},
      q' ∈ g4Q8 → scalarLinearEquiv ℂ (Fin 2 → ℂ) c' = q' * zaunerMatrix → False :=
    fun c' q' hq' h' ↦ not_zaunerMatrix_eq_smul_q8 (g4Q8.inv_mem hq') <| by
      rw [show zaunerMatrix = q'⁻¹ * (q' * zaunerMatrix) by group, ← h',
        (commute_scalarLinearEquiv c' q'⁻¹).eq]
  rcases mem_g4Group_iff.mp hg with ⟨q, hq, z, hz, heq⟩
  rcases mem_zpowers_zaunerMatrix_iff.mp hz with rfl | rfl | rfl
  · rw [mul_one] at heq
    have hdet : c ^ 2 = 1 := by
      have h1 := congrArg LinearEquiv.det heq
      rwa [det_scalarLinearEquiv, Module.finrank_fin_fun, det_eq_one_of_mem_g4Q8 hq] at h1
    rcases sq_eq_one_iff.mp (congrArg Units.val hdet) with h1 | h1
    · left; rw [show c = 1 from Units.ext h1, map_one]
    · right; rw [show c = -1 from Units.ext h1]; rfl
  · exact False.elim (hcontra c hq heq)
  · exfalso
    have hZ2inv : (zaunerMatrix ^ 2)⁻¹ = zaunerMatrix :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ, zaunerMatrix_cubed])
    refine hcontra c⁻¹ (zaunerMatrix_conj_mem_g4Q8 (g4Q8.inv_mem hq)) ?_
    rw [map_inv (scalarLinearEquiv ℂ (Fin 2 → ℂ)) c, heq, mul_inv_rev, hZ2inv]; group

/-- Exact center order `Nat.card (Subgroup.center (shephardToddRealization .G4)) = 2`. -/
theorem card_center_realization_G4 :
    Nat.card (Subgroup.center (shephardToddRealization .G4)) = 2 := by
  rw [shephardToddRealization_G4]; change Nat.card (Subgroup.center g4Group) = 2
  have hg4NegOne_mem : g4NegOne ∈ g4Group := (g4Group_eq_sup ▸ le_sup_left) g4NegOne_mem_g4Q8
  have hneg_cent : (⟨g4NegOne, hg4NegOne_mem⟩ : g4Group) ∈ Subgroup.center g4Group :=
    Subgroup.mem_center_iff.mpr fun ⟨g, _⟩ ↦ Subtype.ext (commute_scalarLinearEquiv (-1) g).symm.eq
  let f : Bool → Subgroup.center g4Group := fun b ↦
    if b then ⟨⟨g4NegOne, hg4NegOne_mem⟩, hneg_cent⟩ else 1
  have hbij : Function.Bijective f :=
    ⟨fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂
      exacts [rfl, False.elim (g4NegOne_ne_one (congrArg (fun x ↦ x.1.1) h).symm),
        False.elim (g4NegOne_ne_one (congrArg (fun x ↦ x.1.1) h)), rfl],
     fun ⟨⟨g, hg⟩, hcent⟩ ↦ by
       rcases eq_one_or_g4NegOne_of_mem_center_g4Group hg hcent with rfl | rfl
       exacts [⟨false, Subtype.ext (Subtype.ext rfl)⟩, ⟨true, Subtype.ext (Subtype.ext rfl)⟩]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]; decide

/-- Irreducibility of the canonical realization `shephardToddRealization .G4`. -/
theorem isIrreducible_realization_G4 :
    (shephardToddRealization .G4).linearRepresentation.IsIrreducible := by
  rw [shephardToddRealization_G4]
  change g4Group.linearRepresentation.IsIrreducible
  exact isIrreducible_linearRepresentation_mono (g4Group_eq_sup ▸ le_sup_left) isIrreducible_g4Q8

private lemma map_conjMulEquiv_refl {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) :
    G.map (LinearEquiv.conjMulEquiv (LinearEquiv.refl K V)).toMonoidHom = G := by
  have h : (LinearEquiv.conjMulEquiv (LinearEquiv.refl K V)).toMonoidHom = MonoidHom.id _ := by
    ext; rfl
  rw [h, Subgroup.map_id]

/-- Ground witness for `ShephardToddPrimitive.G4`: `shephardToddRealization .G4` satisfies all
four hypotheses of `shephard_todd_classification` and its exceptional third disjunct. -/
theorem ground_witness_G4 :
    let G := shephardToddRealization .G4
    Finite G ∧
      G ≠ ⊥ ∧
      G.IsReflectionGroup ∧
      G.linearRepresentation.IsIrreducible ∧
      (∃ (P : ShephardToddPrimitive)
          (φ : (Fin ShephardToddPrimitive.G4.rank → ℂ) ≃ₗ[ℂ] (Fin P.rank → ℂ)),
        P.rank = Module.finrank ℂ (Fin ShephardToddPrimitive.G4.rank → ℂ) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = shephardToddRealization P ∧
        Nat.card G = P.groupOrder ∧
        Nat.card (Subgroup.center G) = P.centerOrder) := by
  refine ⟨finite_realization_G4, shephardToddRealization_ne_bot .G4,
    isReflectionGroup_shephardToddRealization .G4, isIrreducible_realization_G4, ?_⟩
  rw [Module.finrank_fin_fun]
  exact ⟨.G4, LinearEquiv.refl ℂ _, rfl, map_conjMulEquiv_refl _, card_realization_G4,
    card_center_realization_G4⟩

/-- Separation of the order-`24` imprimitive reflection group `G(12, 12, 2)` from all $34$
exceptional primitive realizations: `imprimitiveGroupG ℂ (Fin 2) 1 12` satisfies the hypotheses
and first disjunct of `shephard_todd_classification`, yet fails the exceptional third disjunct for
every `P : ShephardToddPrimitive`. -/
theorem not_satisfies_exceptional_imprimitive_G_one_twelve :
    let G := imprimitiveGroupG ℂ (Fin 2) 1 12
    Finite G ∧
      G ≠ ⊥ ∧
      G.IsReflectionGroup ∧
      G.linearRepresentation.IsIrreducible ∧
      (∃ (d e : ℕ) (φ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin (Module.finrank ℂ (Fin 2 → ℂ)) → ℂ)),
        2 ≤ d * e ∧ (d * e, e, Module.finrank ℂ (Fin 2 → ℂ)) ≠ (2, 2, 2) ∧
        (Module.finrank ℂ (Fin 2 → ℂ) = 1 → e = 1) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
          imprimitiveGroupG ℂ (Fin (Module.finrank ℂ (Fin 2 → ℂ))) d e) ∧
      ¬ (∃ (P : ShephardToddPrimitive) (φ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin P.rank → ℂ)),
        P.rank = Module.finrank ℂ (Fin 2 → ℂ) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = shephardToddRealization P ∧
        Nat.card G = P.groupOrder ∧
        Nat.card (Subgroup.center G) = P.centerOrder) := by
  have hfin : Finite (imprimitiveGroupG ℂ (Fin 2) 1 12) := finite_imprimitiveGroupG (by decide)
  have hcard : Nat.card (imprimitiveGroupG ℂ (Fin 2) 1 12) = 24 := by
    rw [card_imprimitiveGroupG_complex (by decide) (by decide) (by decide)]; decide
  refine ⟨hfin, fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard; omega,
    isReflectionGroup_imprimitiveGroupG 1 12,
    isIrreducible_imprimitiveGroupG_complex (by decide) (by simp) (by simp), ?_, ?_⟩
  · rw [Module.finrank_fin_fun]
    exact ⟨1, 12, LinearEquiv.refl ℂ _, by decide, by decide, by simp, map_conjMulEquiv_refl _⟩
  · rintro ⟨P, φ, -, hmap, hPcard, -⟩
    rw [hcard] at hPcard
    have hP : P = .G4 := by revert hPcard; cases P <;> decide
    subst hP; rw [shephardToddRealization_G4] at hmap
    let ξ : ℂˣ := primRootUnits 12
    have hprim := isPrimitiveRoot_primRootUnits (m := 12) (by decide)
    let ξu : rootsOfUnity (1 * 12) ℂ :=
      ⟨ξ, (mem_rootsOfUnity _ _).mpr (by simpa using hprim.pow_eq_one)⟩
    let g₀ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      coordScaleLinearEquiv (0 : Fin 2) ξ * coordScaleLinearEquiv (1 : Fin 2) ξ⁻¹
    have hg₀ : g₀ ∈ imprimitiveGroupG ℂ (Fin 2) 1 12 := by
      refine mem_imprimitiveGroupG_iff.mpr ⟨![ξu, ξu⁻¹], 1, by simp [Fin.prod_univ_two], ?_⟩
      refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
        · dsimp only [ξu]; simp [g₀, mul_apply_eq_comp]
    have hdet : g₀.det = 1 := by simp [g₀, coordScaleLinearEquiv_def, det_diagLinearEquiv]
    let φ' : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := φ
    have hdet_h : (LinearEquiv.conjMulEquiv φ' g₀).det = 1 :=
      (LinearEquiv.det_conjMulEquiv φ' g₀).trans hdet
    obtain ⟨q, hq, z, hz, hqz⟩ := mem_g4Group_iff.mp
      (hmap ▸ Subgroup.mem_map_of_mem (LinearEquiv.conjMulEquiv φ).toMonoidHom hg₀)
    change LinearEquiv.conjMulEquiv φ' g₀ = q * z at hqz
    have hz_det : z.det = 1 := by
      have hd := (congrArg LinearEquiv.det hqz).symm
      rwa [hdet_h, map_mul, det_eq_one_of_mem_g4Q8 hq, one_mul] at hd
    obtain rfl := eq_one_of_mem_zpowers_zaunerMatrix_of_det hz hz_det
    rw [mul_one] at hqz
    have hg4 : g₀ ^ 4 = 1 := (LinearEquiv.conjMulEquiv φ').injective <| by
      rw [map_pow, map_one]; exact hqz ▸ pow_four_eq_one_of_mem_g4Q8 hq
    have h0 := congr_fun (LinearEquiv.congr_fun hg4 ![1, 0]) 0
    have hval : ξ ^ 4 = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val,
        show (ξ : ℂ) ^ 4 = (ξ : ℂ) * ((ξ : ℂ) * ((ξ : ℂ) * (ξ : ℂ))) by ring]
      simpa [g₀, pow_succ, mul_apply_eq_comp, mul_assoc] using h0
    have hdvd := hprim.dvd_of_pow_eq_one 4 hval
    omega

/-- Ground witness for the imprimitive branch of `shephard_todd_classification`:
`imprimitiveGroupG ℂ (Fin 2) 2 1` (`G(2, 1, 2)`, order `8`) satisfies all four hypotheses and
the first disjunct of `shephard_todd_classification`. -/
theorem ground_witness_imprimitive_G212 :
    let G := imprimitiveGroupG ℂ (Fin 2) 2 1
    Finite G ∧
      G ≠ ⊥ ∧
      G.IsReflectionGroup ∧
      G.linearRepresentation.IsIrreducible ∧
      (∃ (d e : ℕ) (φ : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin (Module.finrank ℂ (Fin 2 → ℂ)) → ℂ)),
        2 ≤ d * e ∧ (d * e, e, Module.finrank ℂ (Fin 2 → ℂ)) ≠ (2, 2, 2) ∧
        (Module.finrank ℂ (Fin 2 → ℂ) = 1 → e = 1) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
          imprimitiveGroupG ℂ (Fin (Module.finrank ℂ (Fin 2 → ℂ))) d e) := by
  have hcard : Nat.card (imprimitiveGroupG ℂ (Fin 2) 2 1) = 8 := by
    rw [card_imprimitiveGroupG_complex (by decide) (by decide) (by decide)]; decide
  refine ⟨finite_imprimitiveGroupG (by decide),
    fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard; omega,
    isReflectionGroup_imprimitiveGroupG 2 1,
    isIrreducible_imprimitiveGroupG_complex (by decide) (by simp) (by simp), ?_⟩
  rw [Module.finrank_fin_fun]
  exact ⟨2, 1, LinearEquiv.refl ℂ _, by decide, by decide, by simp, map_conjMulEquiv_refl _⟩

/-- Ground witness for the Type $A_r$ branch of `shephard_todd_classification`:
`(permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range` (`S_5` on `H_0(ℂ, 5)`, rank `4`,
order `120`) satisfies all four hypotheses and the second disjunct of
`shephard_todd_classification`. -/
theorem ground_witness_typeA4 :
    let G := (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range
    Finite G ∧
      G ≠ ⊥ ∧
      G.IsReflectionGroup ∧
      G.linearRepresentation.IsIrreducible ∧
      (∃ φ : zeroSumHyperplane ℂ (Fin 5) ≃ₗ[ℂ]
          zeroSumHyperplane ℂ (Fin (Module.finrank ℂ (zeroSumHyperplane ℂ (Fin 5)) + 1)),
        4 ≤ Module.finrank ℂ (zeroSumHyperplane ℂ (Fin 5)) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
          (permZeroSumLinearEquiv (R := ℂ)
            (ι := Fin (Module.finrank ℂ (zeroSumHyperplane ℂ (Fin 5)) + 1))).range) := by
  obtain ⟨hrank, hne_bot, hrefl, hirr, -, -, -⟩ :=
    not_order_120_imprimitive_or_shephardTodd_rank_four
  have hfin : Finite (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).range :=
    Finite.of_surjective _ (permZeroSumLinearEquiv (R := ℂ) (ι := Fin 5)).rangeRestrict_surjective
  refine ⟨hfin, hne_bot, hrefl, hirr, ?_⟩
  rw [hrank]
  exact ⟨LinearEquiv.refl ℂ _, by decide, map_conjMulEquiv_refl _⟩

private lemma card_map_conjMulEquiv {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [AddCommMonoid W] [Module K V] [Module K W]
    (G : Subgroup (V ≃ₗ[K] V)) (φ : V ≃ₗ[K] W) :
    Nat.card (G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom) = Nat.card G :=
  (Nat.card_congr (Equiv.ofBijective
    (fun g : G ↦ (⟨LinearEquiv.conjMulEquiv φ g.1, Subgroup.mem_map_of_mem _ g.2⟩ :
      G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom))
    ⟨fun _ _ h ↦ Subtype.ext ((LinearEquiv.conjMulEquiv φ).injective (congrArg Subtype.val h)),
     fun ⟨_, hg⟩ ↦ let ⟨g, hgG, hge⟩ := Subgroup.mem_map.mp hg
       ⟨⟨g, hgG⟩, Subtype.ext hge⟩⟩)).symm

private abbrev STConclusion (V : Type) [AddCommGroup V] [Module ℂ V]
    (G : Subgroup (V ≃ₗ[ℂ] V)) : Prop :=
  (∃ (d e : ℕ) (φ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)),
    2 ≤ d * e ∧ (d * e, e, Module.finrank ℂ V) ≠ (2, 2, 2) ∧
    (Module.finrank ℂ V = 1 → e = 1) ∧
    G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
      imprimitiveGroupG ℂ (Fin (Module.finrank ℂ V)) d e) ∨
  (∃ φ : V ≃ₗ[ℂ] zeroSumHyperplane ℂ (Fin (Module.finrank ℂ V + 1)),
    4 ≤ Module.finrank ℂ V ∧
    G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
      (permZeroSumLinearEquiv (R := ℂ) (ι := Fin (Module.finrank ℂ V + 1))).range) ∨
  (∃ (P : ShephardToddPrimitive) (φ : V ≃ₗ[ℂ] (Fin P.rank → ℂ)),
    P.rank = Module.finrank ℂ V ∧
    G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = shephardToddRealization P ∧
    Nat.card G = P.groupOrder ∧
    Nat.card (Subgroup.center G) = P.centerOrder)

private lemma finite_of_map_conjMulEquiv {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [AddCommMonoid W] [Module K V] [Module K W] {G : Subgroup (V ≃ₗ[K] V)}
    {H : Subgroup (W ≃ₗ[K] W)} [Finite H] (φ : V ≃ₗ[K] W)
    (hmap : G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = H) : Finite G :=
  Finite.of_injective (fun g : G ↦ (⟨LinearEquiv.conjMulEquiv φ g.1,
    hmap ▸ Subgroup.mem_map_of_mem _ g.2⟩ : H))
    fun _ _ h ↦ Subtype.ext ((LinearEquiv.conjMulEquiv φ).injective (congrArg Subtype.val h))

private lemma not_shephardTodd_conclusion_of_infinite {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Subgroup (V ≃ₗ[ℂ] V)} (hInf : Infinite G) (hconc : STConclusion V G) : False := by
  rcases hconc with ⟨d, e, φ, hde, -, -, hmap⟩ | ⟨φ, -, hmap⟩ | ⟨P, -, -, -, hcard, -⟩
  · have : Finite (imprimitiveGroupG ℂ (Fin (Module.finrank ℂ V)) d e) :=
      finite_imprimitiveGroupG (by omega)
    have _ := finite_of_map_conjMulEquiv φ hmap; exact not_finite G
  · have : Finite (permZeroSumLinearEquiv (R := ℂ) (ι := Fin (Module.finrank ℂ V + 1))).range :=
      Finite.of_surjective _ (permZeroSumLinearEquiv (R := ℂ)
        (ι := Fin (Module.finrank ℂ V + 1))).rangeRestrict_surjective
    have _ := finite_of_map_conjMulEquiv φ hmap; exact not_finite G
  · rw [Nat.card_eq_zero_of_infinite] at hcard; exact P.groupOrder_ne_zero hcard.symm

private lemma not_shephardTodd_conclusion_of_not_isReflectionGroup {V : Type} [AddCommGroup V]
    [Module ℂ V] {G : Subgroup (V ≃ₗ[ℂ] V)} (hNotRefl : ¬ G.IsReflectionGroup)
    (hconc : STConclusion V G) : False := by
  rcases hconc with ⟨d, e, φ, -, -, -, hmap⟩ | ⟨φ, -, hmap⟩ | ⟨P, φ, -, hmap, -, -⟩
  · exact hNotRefl
      (isReflectionGroup_of_map_conjMulEquiv φ hmap (isReflectionGroup_imprimitiveGroupG d e))
  · exact hNotRefl (isReflectionGroup_of_map_conjMulEquiv φ hmap
      (isReflectionGroup_range_permZeroSumLinearEquiv _))
  · exact hNotRefl (isReflectionGroup_of_map_conjMulEquiv φ hmap
      (isReflectionGroup_shephardToddRealization P))

/-- **Sharpness of the Shephard–Todd Hypotheses**: none of the four hypotheses on `G` in
`shephard_todd_classification` (`Finite G`, `G ≠ ⊥`, `G.IsReflectionGroup`,
`G.linearRepresentation.IsIrreducible`) can be dropped, as witnessed by:
1. the infinite irreducible reflection group `⟨S, diag(2, 1)⟩ ≤ GL_2(ℂ)`;
2. the trivial group `⊥ ≤ GL_1(ℂ)`;
3. the quaternion group `Q_8 = ⟨Z (Z^S)⁻¹, (Z^S)⁻¹ Z⟩ ≤ GL_2(ℂ)` (order `8`, det `1`);
4. the reducible imprimitive reflection group `G(2, 2, 2) ≤ GL_2(ℂ)` (order `4`). -/
theorem sharpness_shephard_todd_hypotheses :
    let stConc : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        Subgroup (V ≃ₗ[ℂ] V) → Prop := fun V _ _ _ G ↦
      (∃ (d e : ℕ) (φ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)),
        2 ≤ d * e ∧ (d * e, e, Module.finrank ℂ V) ≠ (2, 2, 2) ∧
        (Module.finrank ℂ V = 1 → e = 1) ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
          imprimitiveGroupG ℂ (Fin (Module.finrank ℂ V)) d e) ∨
      (∃ φ : V ≃ₗ[ℂ] zeroSumHyperplane ℂ (Fin (Module.finrank ℂ V + 1)),
        4 ≤ Module.finrank ℂ V ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom =
          (permZeroSumLinearEquiv (R := ℂ) (ι := Fin (Module.finrank ℂ V + 1))).range) ∨
      (∃ (P : ShephardToddPrimitive) (φ : V ≃ₗ[ℂ] (Fin P.rank → ℂ)),
        P.rank = Module.finrank ℂ V ∧
        G.map (LinearEquiv.conjMulEquiv φ).toMonoidHom = shephardToddRealization P ∧
        Nat.card G = P.groupOrder ∧
        Nat.card (Subgroup.center G) = P.centerOrder)
    let G₁ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :=
      Subgroup.closure
        {shiftReflection ℂ, coordScaleLinearEquiv (0 : Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero)}
    let G₂ : Subgroup ((Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) := ⊥
    let G₃ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :=
      Subgroup.closure {zaunerMatrix * zaunerConjS⁻¹, zaunerConjS⁻¹ * zaunerMatrix}
    let G₄ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) := imprimitiveGroupG ℂ (Fin 2) 1 2
    (¬ Finite G₁ ∧ G₁ ≠ ⊥ ∧ G₁.IsReflectionGroup ∧ G₁.linearRepresentation.IsIrreducible ∧
        ¬ stConc (Fin 2 → ℂ) G₁) ∧
      (Finite G₂ ∧ ¬ (G₂ ≠ ⊥) ∧ G₂.IsReflectionGroup ∧ G₂.linearRepresentation.IsIrreducible ∧
        ¬ stConc (Fin 1 → ℂ) G₂) ∧
      (Finite G₃ ∧ G₃ ≠ ⊥ ∧ ¬ G₃.IsReflectionGroup ∧ G₃.linearRepresentation.IsIrreducible ∧
        ¬ stConc (Fin 2 → ℂ) G₃) ∧
      (Finite G₄ ∧ G₄ ≠ ⊥ ∧ G₄.IsReflectionGroup ∧ ¬ G₄.linearRepresentation.IsIrreducible ∧
        ¬ stConc (Fin 2 → ℂ) G₄) := by
  intro stConc G₁ G₂ G₃ G₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · let a := coordScaleLinearEquiv (0 : Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero)
    have ha_mem : a ∈ G₁ := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have hS_mem : shiftReflection ℂ ∈ G₁ := Subgroup.subset_closure (Set.mem_insert _ _)
    have ha_pow : ∀ n : ℕ, (a ^ n) ![1, 0] 0 = ((2 ^ n : ℕ) : ℂ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, coordScaleLinearEquiv_apply]; simp [ih, pow_succ']
    have hInf₁ : Infinite G₁ := Infinite.of_injective
      (fun n : ℕ ↦ (⟨a ^ n, Subgroup.pow_mem _ ha_mem n⟩ : G₁)) fun m n h ↦ by
        have h0 := congr_fun (LinearEquiv.congr_fun (congrArg Subtype.val h) ![1, 0]) 0
        dsimp only at h0; rw [ha_pow m, ha_pow n] at h0
        exact Nat.pow_right_injective (by decide) (Nat.cast_inj.mp h0)
    have hne₁ : G₁ ≠ ⊥ := fun hbot ↦
      isReflection_shiftReflection_complex.ne_one (Subgroup.mem_bot.mp (hbot ▸ hS_mem))
    have hrefl₁ : G₁.IsReflectionGroup :=
      Subgroup.isReflectionGroup_closure_of_forall_isReflection <| by
        rintro _ (rfl | rfl)
        · exact isReflection_shiftReflection_complex
        · exact isReflection_coordScaleLinearEquiv fun h ↦ by
            have hv := congrArg Units.val h; norm_num at hv
    have hirr₁ : G₁.linearRepresentation.IsIrreducible := by
      have : Nontrivial (Fin 2 → ℂ) := inferInstance
      refine isIrreducible_of_eq_bot_or_eq_top fun S ↦ ?_
      by_cases hbot : S.toSubmodule = ⊥
      · left; exact Subrepresentation.toSubmodule_injective hbot
      · right; refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun x _ ↦ ?_)
        obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨w, hwS, hw0⟩ : ∃ w ∈ S.toSubmodule, w 0 ≠ 0 := by
          by_cases hv : v 0 = 0
          · exact ⟨shiftReflection ℂ v, S.apply_mem_toSubmodule ⟨_, hS_mem⟩ hvS,
              by simpa using fun h1 ↦ hv0 (fin2_ext hv h1)⟩
          · exact ⟨v, hvS, hv⟩
        have he0 : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
          have hu : a w - w = w 0 • (![1, 0] : Fin 2 → ℂ) :=
            fin2_ext (by simp [a]; ring) (by simp [a])
          have hmem := S.toSubmodule.sub_mem (S.apply_mem_toSubmodule ⟨_, ha_mem⟩ hwS) hwS
          change a w - w ∈ S.toSubmodule at hmem; rw [hu] at hmem
          simpa [smul_smul, inv_mul_cancel₀ hw0] using S.toSubmodule.smul_mem (w 0)⁻¹ hmem
        have he1 : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule :=
          (fin2_ext (by simp) (by simp) : shiftReflection ℂ ![1, 0] = (![0, 1] : Fin 2 → ℂ)) ▸
            S.apply_mem_toSubmodule ⟨_, hS_mem⟩ he0
        rw [show x = x 0 • (![1, 0] : Fin 2 → ℂ) + x 1 • (![0, 1] : Fin 2 → ℂ) from
          fin2_ext (by simp) (by simp)]
        exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ he0) (S.toSubmodule.smul_mem _ he1)
    exact ⟨@not_finite G₁ hInf₁, hne₁, hrefl₁, hirr₁,
      fun h ↦ not_shephardTodd_conclusion_of_infinite hInf₁ h⟩
  · have hirr₂ : G₂.linearRepresentation.IsIrreducible := by
      have : Nontrivial (Fin 1 → ℂ) := inferInstance
      refine isIrreducible_of_eq_bot_or_eq_top fun S ↦ ?_
      have hle : Module.finrank ℂ S.toSubmodule ≤ 1 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le S.toSubmodule
      interval_cases hfin : Module.finrank ℂ S.toSubmodule
      · left; exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp hfin)
      · right; exact Subrepresentation.toSubmodule_injective
          (show S.toSubmodule = (⊤ : Submodule ℂ (Fin 1 → ℂ)) from
            Submodule.eq_of_le_of_finrank_eq le_top
              (by rw [hfin, finrank_top, Module.finrank_fin_fun]))
    refine ⟨inferInstance, not_not.mpr rfl, Subgroup.isReflectionGroup_bot, hirr₂, ?_⟩
    rintro (⟨d, e, φ, hde, -, h1, hmap⟩ | ⟨-, hr, -⟩ | ⟨P, -, hr, -⟩)
    · have he1 : e = 1 := h1 (Module.finrank_fin_fun ℂ); subst he1; have hd : 1 ≤ d := by omega
      dsimp only [G₂] at hmap; rw [Subgroup.map_bot, Module.finrank_fin_fun] at hmap
      have hc := congrArg (fun H : Subgroup ((Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) ↦ Nat.card H)
        hmap.symm
      rw [card_imprimitiveGroupG_complex (by decide) hd (by decide), Subgroup.card_bot] at hc
      simp at hc; omega
    · rw [Module.finrank_fin_fun] at hr; omega
    · rw [Module.finrank_fin_fun] at hr; have := P.two_le_rank; omega
  · have hG₃ : G₃ = g4Q8 := rfl
    have hne₃ : G₃ ≠ ⊥ := fun hbot ↦ by
      have hc := card_g4Q8; rw [← hG₃, hbot, Subgroup.card_bot] at hc; omega
    have huS : zaunerConjS.IsUnitary := zaunerConjS_def ▸
      (isUnitary_shiftReflection_complex.mul isUnitary_zaunerMatrix).mul
        isUnitary_shiftReflection_complex.inv
    have huQ8 : ∀ r ∈ G₃, r.IsUnitary := fun r hr ↦ LinearEquiv.mem_unitarySubgroup_iff.mp <|
      (Subgroup.closure_le (LinearEquiv.unitarySubgroup ℂ (Fin 2 → ℂ))).mpr (by
        rintro _ (rfl | rfl)
        · exact LinearEquiv.mem_unitarySubgroup_iff.mpr (isUnitary_zaunerMatrix.mul huS.inv)
        · exact LinearEquiv.mem_unitarySubgroup_iff.mpr (huS.inv.mul isUnitary_zaunerMatrix)) hr
    have hnotRefl₃ : ¬ G₃.IsReflectionGroup := fun hRefl ↦ hne₃ <| by
      have hrefl_empty : G₃.reflections = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r ⟨hrG, hr⟩ ↦
        det_ne_one_of_isUnitary_of_isReflection (huQ8 r hrG) hr (det_eq_one_of_mem_g4Q8 hrG)
      rw [← hRefl, Subgroup.reflectionSubgroup_def, hrefl_empty, Subgroup.closure_empty]
    exact ⟨finite_g4Q8, hne₃, hnotRefl₃, isIrreducible_g4Q8,
      fun h ↦ not_shephardTodd_conclusion_of_not_isReflectionGroup hnotRefl₃ h⟩
  · have hcard₄ : Nat.card G₄ = 4 := by
      rw [show G₄ = imprimitiveGroupG ℂ (Fin 2) 1 2 from rfl,
        card_imprimitiveGroupG_complex (by decide) (by decide) (by decide)]; decide
    refine ⟨finite_imprimitiveGroupG (by decide),
      fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard₄; omega,
      isReflectionGroup_imprimitiveGroupG 1 2, not_isIrreducible_imprimitiveGroupG_two_two_two, ?_⟩
    rintro (⟨d, e, φ, hde, hne222, -, hmap⟩ | ⟨-, hr, -⟩ | ⟨P, -, -, -, hPcard, -⟩)
    · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hde
      have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hde
      have hc := congrArg (fun H : Subgroup ((Fin (Module.finrank ℂ (Fin 2 → ℂ)) → ℂ) ≃ₗ[ℂ]
          (Fin (Module.finrank ℂ (Fin 2 → ℂ)) → ℂ)) ↦ Nat.card H) hmap
      rw [card_map_conjMulEquiv, hcard₄, Module.finrank_fin_fun,
        card_imprimitiveGroupG_complex (by decide) hd he] at hc
      rw [Module.finrank_fin_fun] at hne222
      have hprod : d * (d * e) = 2 := by
        have hfact : (2 : ℕ).factorial = 2 := by decide
        rw [show 2 - 1 = 1 from rfl, pow_one, hfact] at hc; omega
      have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) ⟨d * e, hprod.symm⟩
      interval_cases d
      · have he2 : e = 2 := by omega
        subst he2; exact hne222 rfl
      · omega
    · rw [Module.finrank_fin_fun] at hr; omega
    · rw [hcard₄] at hPcard; revert hPcard; cases P <;> decide

end SeparationAndStructure

end ComplexReflectionGroup

end
