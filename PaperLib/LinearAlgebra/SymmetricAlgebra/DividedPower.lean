module

public import PaperLib.LinearAlgebra.SymmetricPower.Polarization
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

import Mathlib.RingTheory.GradedAlgebra.RingHom
import TauCeti.Data.Finsupp.Multiset

/-!
# Divided-Power Algebra Comparison, Factorial Scaling, Rational Isomorphism, and Sharpness

This module develops the universal `R`-algebra comparison homomorphism between the symmetric
algebra $\mathrm{Sym}_R(M)$ and Roby's universal divided-power algebra $\Gamma_R(M)$:

1. **Universal comparison** (`SymmetricAlgebra.toDividedPowerAlgebra`): extends $m \mapsto
   \gamma_1(m)$ over any commutative semiring $R$ and $R$-module $M$, with uniqueness on degree-one
   generators (`SymmetricAlgebra.eq_toDividedPowerAlgebra_of_apply_ι`).
2. **Factorial scaling, grading, augmentation, functoriality, and symmetric-tensor triangle**:
   maps $\iota_{R, M}(m)^n \mapsto n! \cdot \gamma_n(m)$
   (`SymmetricAlgebra.toDividedPowerAlgebra_ι_pow`), restricts to homogeneous pieces
   (`SymmetricAlgebra.toDividedPowerHomogeneous`,
   `SymmetricAlgebra.decompose_toDividedPowerAlgebra`), intertwines augmentations and functorial
   maps (`SymmetricAlgebra.augmentation_toDividedPowerAlgebra`,
   `SymmetricAlgebra.map_toDividedPowerAlgebra`), and factors `SymmetricPower.toSymmetricTensors`
   through `DividedPowerAlgebra.symmetricTensorMap`
   (`SymmetricAlgebra.symmetricTensorMap_comp_toDividedPowerHomogeneous`).
3. **Characteristic-zero cancellative injectivity on free modules**: over any characteristic-zero
   commutative semiring $R$ with cancellative nonzero multiplication and free $R$-module $M$,
   `SymmetricAlgebra.toDividedPowerHomogeneous` and `SymmetricAlgebra.toDividedPowerAlgebra` are
   injective (`SymmetricAlgebra.toDividedPowerHomogeneous_injective_of_free`,
   `SymmetricAlgebra.toDividedPowerAlgebra_injective_of_free`).
4. **Basis-free isomorphism over $\mathbb{Q}$-algebras**: over any commutative $\mathbb{Q}$-algebra
   $R$ and arbitrary $R$-module $M$ (no freeness or finiteness assumption), constructs the inverse
   morphism `DividedPowerAlgebra.toSymmetricAlgebra` ($\gamma_n(m) \mapsto (n!)^{-1} \cdot
   \iota_{R, M}(m)^n$) and the canonical isomorphism `SymmetricAlgebra.equivDividedPowerAlgebra`.
5. **Integral and modular sharpness**: over $R = M = \mathbb{Z}$, `toDividedPowerAlgebra ℤ ℤ` is
   injective (`SymmetricAlgebra.toDividedPowerAlgebra_int_injective`) yet misses $\gamma_2(1)$
   (`SymmetricAlgebra.dp_two_one_notMem_range_toDividedPowerAlgebra_int`,
   `SymmetricAlgebra.not_surjective_toDividedPowerAlgebra_int`); over $R = M =
   \mathbb{Z}/2\mathbb{Z}$, `toDividedPowerAlgebra (ZMod 2) (ZMod 2)` is neither injective nor
   surjective (`SymmetricAlgebra.not_injective_toDividedPowerAlgebra_zmod_two`,
   `SymmetricAlgebra.not_surjective_toDividedPowerAlgebra_zmod_two`).

## Main declarations

- `SymmetricAlgebra.toDividedPowerAlgebra`, `SymmetricAlgebra.toDividedPowerAlgebra_ι`,
  `SymmetricAlgebra.toDividedPowerAlgebra_comp_ι`,
  `SymmetricAlgebra.eq_toDividedPowerAlgebra_of_apply_ι`
- `SymmetricAlgebra.toDividedPowerAlgebra_ι_pow`, `SymmetricAlgebra.toDividedPowerHomogeneous`,
  `SymmetricAlgebra.decompose_toDividedPowerAlgebra`,
  `SymmetricAlgebra.augmentation_toDividedPowerAlgebra`,
  `SymmetricAlgebra.map_toDividedPowerAlgebra`,
  `SymmetricAlgebra.symmetricTensorMap_comp_toDividedPowerHomogeneous`
- `SymmetricAlgebra.toDividedPowerHomogeneous_injective_of_free`,
  `SymmetricAlgebra.toDividedPowerAlgebra_injective_of_free`
- `DividedPowerAlgebra.toSymmetricAlgebra`, `SymmetricAlgebra.equivDividedPowerAlgebra`
- `SymmetricAlgebra.toDividedPowerAlgebra_int_injective`,
  `SymmetricAlgebra.dp_two_one_notMem_range_toDividedPowerAlgebra_int`,
  `SymmetricAlgebra.not_surjective_toDividedPowerAlgebra_int`,
  `SymmetricAlgebra.ι_zmod_two_one_sq_ne_zero`,
  `SymmetricAlgebra.toDividedPowerAlgebra_zmod_two_ι_one_sq`,
  `SymmetricAlgebra.not_injective_toDividedPowerAlgebra_zmod_two`,
  `SymmetricAlgebra.dp_two_one_notMem_range_toDividedPowerAlgebra_zmod_two`,
  `SymmetricAlgebra.not_surjective_toDividedPowerAlgebra_zmod_two`
-/

public section

open scoped TensorProduct

namespace SymmetricAlgebra

/-! ### Universal comparison homomorphism, factorial scaling, grading, and functoriality -/

section CommSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The canonical divided-power comparison `R`-algebra homomorphism
$\Theta_{R, M} : \mathrm{Sym}_R(M) \to \Gamma_R(M)$ extending $m \mapsto \gamma_1(m)$. -/
noncomputable def toDividedPowerAlgebra : SymmetricAlgebra R M →ₐ[R] DividedPowerAlgebra R M :=
  SymmetricAlgebra.lift (DividedPowerAlgebra.embed R M)

/-- Explicit definition of `SymmetricAlgebra.toDividedPowerAlgebra`. -/
theorem toDividedPowerAlgebra_def :
    toDividedPowerAlgebra R M = SymmetricAlgebra.lift (DividedPowerAlgebra.embed R M) := by
  rfl

variable {R M}

/-- Evaluating `toDividedPowerAlgebra R M` on a degree-one generator `ι R M m` yields `dp R 1 m`. -/
@[simp, grind =]
theorem toDividedPowerAlgebra_ι (m : M) :
    toDividedPowerAlgebra R M (ι R M m) = DividedPowerAlgebra.dp R 1 m := by
  rw [toDividedPowerAlgebra_def, lift_ι_apply, DividedPowerAlgebra.embed_def]

variable (R M) in
/-- Precomposing `toDividedPowerAlgebra R M` with `ι R M` recovers
`DividedPowerAlgebra.embed R M`. -/
@[simp, grind =]
theorem toDividedPowerAlgebra_comp_ι :
    (toDividedPowerAlgebra R M).toLinearMap ∘ₗ ι R M = DividedPowerAlgebra.embed R M := by
  ext m
  exact toDividedPowerAlgebra_ι m

/-- Uniqueness of `toDividedPowerAlgebra R M` among `R`-algebra homomorphisms agreeing on
degree-one generators `ι R M m`. -/
theorem eq_toDividedPowerAlgebra_of_apply_ι
    {g : SymmetricAlgebra R M →ₐ[R] DividedPowerAlgebra R M}
    (hg : ∀ m : M, g (ι R M m) = DividedPowerAlgebra.dp R 1 m) :
    g = toDividedPowerAlgebra R M := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  simpa [LinearMap.comp_apply] using hg m

/-- **Factorial scaling law** (`nsmul` form): $\Theta_{R, M}(\iota_{R, M}(m)^n) = n! \cdot
\gamma_n(m)$. -/
@[simp, grind =]
theorem toDividedPowerAlgebra_ι_pow (m : M) (n : ℕ) :
    toDividedPowerAlgebra R M (ι R M m ^ n) = n.factorial • DividedPowerAlgebra.dp R n m := by
  rw [map_pow, toDividedPowerAlgebra_ι, ← DividedPowerAlgebra.natFactorial_mul_dp_eq,
    nsmul_eq_mul]

/-- **Factorial scaling law** (ring multiplication form):
`toDividedPowerAlgebra R M (ι R M m ^ n) = (n.factorial : DividedPowerAlgebra R M) * dp R n m`. -/
theorem toDividedPowerAlgebra_ι_pow_eq_mul (m : M) (n : ℕ) :
    toDividedPowerAlgebra R M (ι R M m ^ n) =
      (n.factorial : DividedPowerAlgebra R M) * DividedPowerAlgebra.dp R n m := by
  rw [toDividedPowerAlgebra_ι_pow, nsmul_eq_mul]

/-- `toDividedPowerAlgebra R M` maps every degree-`n` homogeneous element of `SymmetricAlgebra R M`
into the degree-`n` homogeneous piece of `DividedPowerAlgebra R M`. -/
theorem toDividedPowerAlgebra_mem_homogeneousSubmodule {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :
    toDividedPowerAlgebra R M p ∈
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) n := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ r
  | add x y _ _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
  | mem_mul x hx i y _ ihy =>
      obtain ⟨m, rfl⟩ := hx
      rw [map_mul, toDividedPowerAlgebra_ι, Nat.succ_eq_add_one, add_comm]
      exact DividedPowerAlgebra.mul_mem_homogeneousSubmodule
        (DividedPowerAlgebra.dp_mem_homogeneousSubmodule 1 m) ihy

variable (R M) in
/-- The degree-`n` homogeneous `R`-linear restriction
$\Theta_{R, M, n} : \mathrm{Sym}_R(M)_n \to \Gamma_R^n(M)$ of `toDividedPowerAlgebra R M`. -/
noncomputable def toDividedPowerHomogeneous (n : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n →ₗ[R]
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) n :=
  LinearMap.codRestrict (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) n)
    ((toDividedPowerAlgebra R M).toLinearMap.comp
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n).subtype)
    fun x ↦ toDividedPowerAlgebra_mem_homogeneousSubmodule x.2

variable (R M) in
/-- Explicit definition of `SymmetricAlgebra.toDividedPowerHomogeneous`. -/
theorem toDividedPowerHomogeneous_def (n : ℕ) :
    toDividedPowerHomogeneous R M n =
      LinearMap.codRestrict (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) n)
        ((toDividedPowerAlgebra R M).toLinearMap.comp
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n).subtype)
        fun x ↦ toDividedPowerAlgebra_mem_homogeneousSubmodule x.2 := by
  rfl

/-- The coercion of `toDividedPowerHomogeneous R M n x` to `DividedPowerAlgebra R M` agrees with
`toDividedPowerAlgebra R M x`. -/
@[simp, grind =]
theorem coe_toDividedPowerHomogeneous_apply (n : ℕ)
    (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :
    (toDividedPowerHomogeneous R M n x : DividedPowerAlgebra R M) =
      toDividedPowerAlgebra R M x := by
  rfl

/-- `toDividedPowerAlgebra R M` commutes with degree-`n` homogeneous decomposition via
`toDividedPowerHomogeneous R M n`. -/
theorem decompose_toDividedPowerAlgebra (p : SymmetricAlgebra R M) (n : ℕ) :
    DirectSum.decompose (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M))
        (toDividedPowerAlgebra R M p) n =
      toDividedPowerHomogeneous R M n
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) p n) := by
  let g : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) :=
    ⟨(toDividedPowerAlgebra R M).toRingHom,
      fun hx ↦ toDividedPowerAlgebra_mem_homogeneousSubmodule hx⟩
  apply Subtype.ext
  exact (g.map_directSumDecompose (x := p) (i := n)).symm

variable (R M) in
/-- Augmentation compatibility (`AlgHom.comp` form): $\varepsilon_\Gamma \circ \Theta_{R, M} =
\varepsilon_{R, M}$. -/
@[simp, grind =]
theorem augmentation_comp_toDividedPowerAlgebra :
    (DividedPowerAlgebra.augmentation R M).comp (toDividedPowerAlgebra R M) = algebraMapInv := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  simp [algebraMapInv_ι]

/-- Pointwise augmentation compatibility: `DividedPowerAlgebra.augmentation R M` applied to
`toDividedPowerAlgebra R M p` recovers `algebraMapInv p`. -/
@[simp, grind =]
theorem augmentation_toDividedPowerAlgebra (p : SymmetricAlgebra R M) :
    DividedPowerAlgebra.augmentation R M (toDividedPowerAlgebra R M p) = algebraMapInv p :=
  AlgHom.congr_fun (augmentation_comp_toDividedPowerAlgebra R M) p

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- Naturality of `toDividedPowerAlgebra` (`AlgHom.comp` form) along `f : M →ₗ[R] N`. -/
theorem map_comp_toDividedPowerAlgebra (f : M →ₗ[R] N) :
    (DividedPowerAlgebra.map R f).comp (toDividedPowerAlgebra R M) =
      (toDividedPowerAlgebra R N).comp (SymmetricAlgebra.map R f) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  simp

/-- Pointwise naturality of `toDividedPowerAlgebra` along an `R`-linear map `f : M →ₗ[R] N`. -/
@[simp, grind =]
theorem map_toDividedPowerAlgebra (f : M →ₗ[R] N) (p : SymmetricAlgebra R M) :
    DividedPowerAlgebra.map R f (toDividedPowerAlgebra R M p) =
      toDividedPowerAlgebra R N (SymmetricAlgebra.map R f p) :=
  AlgHom.congr_fun (map_comp_toDividedPowerAlgebra f) p

end CommSemiring

/-! ### Symmetric-tensor comparison triangle and characteristic-zero free injectivity -/

section WordBijection

private theorem sum_single_eq_id_iff {n : ℕ} {w : Fin n → Fin n} :
    (∑ t : Fin n, Finsupp.single (w t) 1 : Fin n →₀ ℕ) =
      ∑ t : Fin n, Finsupp.single t 1 ↔ Function.Bijective w := by
  refine ⟨fun h ↦ Finite.surjective_iff_bijective.mp fun j ↦ ?_,
    fun hw ↦ Equiv.sum_comp (Equiv.ofBijective w hw) (fun t ↦ Finsupp.single t 1)⟩
  apply Finsupp.sum_single_one_apply_ne_zero_iff.mp
  have hj := DFunLike.congr_fun h j
  rw [hj, Finsupp.sum_single_one_apply (fun t : Fin n ↦ t)]
  simp [Finset.filter_eq']

private theorem toTensorPower_toDividedPowerHomogeneous_prod_ι {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (n : ℕ) (m : Fin n → M)
    (hm : ∏ i : Fin n, ι R M (m i) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :
    DividedPowerAlgebra.toTensorPower n
        (toDividedPowerHomogeneous R M n ⟨∏ i, ι R M (m i), hm⟩) =
      ∑ σ : Equiv.Perm (Fin n), ⨂ₜ[R] i, m (σ i) := by
  let l : Fin n →₀ ℕ := ∑ t : Fin n, Finsupp.single t 1
  have hl_apply : ∀ j : Fin n, l j = 1 := fun j ↦ by
    rw [Finsupp.sum_single_one_apply (fun t : Fin n ↦ t)]
    simp [Finset.filter_eq']
  have hl_sum : ∑ j ∈ (Finset.univ : Finset (Fin n)), l j = n := by simp [hl_apply]
  have hl_supp : l.support ⊆ Finset.univ := Finset.subset_univ _
  have hmem : toDividedPowerHomogeneous R M n ⟨∏ i, ι R M (m i), hm⟩ =
      ⟨∏ j ∈ (Finset.univ : Finset (Fin n)), DividedPowerAlgebra.dp R (l j) (m j),
        DividedPowerAlgebra.prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq _ m l hl_sum⟩ := by
    apply Subtype.ext
    simp [hl_apply]
  rw [hmem, DividedPowerAlgebra.toTensorPower_prod_dp_eq_sum_tprod n Finset.univ m l hl_supp hl_sum]
  refine Finset.sum_bij (fun w hw ↦ Equiv.ofBijective w (sum_single_eq_id_iff.mp
      (Finset.mem_filter.mp hw).2))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v _ w _ hEq ↦ funext fun t ↦ congrArg (fun e : Equiv.Perm (Fin n) ↦ e t) hEq)
    (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
        sum_single_eq_id_iff.mpr σ.bijective⟩,
      Equiv.ext fun _ ↦ rfl⟩)
    (fun _ _ ↦ rfl)

end WordBijection

section SymmetricTensorTriangle

variable {R : Type} {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **Commutative triangle with symmetric tensors.** Composing the homogeneous symmetric-power
identification $\mathrm{Sym}_R^n(M) \xrightarrow{\sim} \mathrm{Sym}_R(M)_n$, the degree-$n$
divided-power comparison $\Theta_{R, M, n}$, and Roby's map $\varrho_{R, M, n}$ recovers the
symmetrization map `SymmetricPower.toSymmetricTensors R M n`. -/
theorem symmetricTensorMap_comp_toDividedPowerHomogeneous (n : ℕ) :
    (DividedPowerAlgebra.symmetricTensorMap R M n).comp
        ((toDividedPowerHomogeneous R M n).comp
          (TauCeti.SymmetricPower.equivHomogeneous (R := R) (M := M) n).toLinearMap) =
      SymmetricPower.toSymmetricTensors R M n := by
  refine SymmetricPower.ext fun m ↦ Subtype.ext ?_
  have hm :
      ∏ i : Fin n, ι R M (m i) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n := by
    simpa only [TauCeti.SymmetricPower.toSymmetricAlgebra_tprod] using
      TauCeti.SymmetricPower.toSymmetricAlgebra_mem_homogeneousSubmodule R M n (⨂ₛ[R] i, m i)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TauCeti.SymmetricPower.equivHomogeneous_tprod, DividedPowerAlgebra.coe_symmetricTensorMap_apply,
    SymmetricPower.coe_toSymmetricTensors_apply, SymmetricPower.toTensorPower_tprod] using
    toTensorPower_toDividedPowerHomogeneous_prod_ι n m hm

/-- Pointwise form of the commutative triangle: composing `equivHomogeneous`,
`toDividedPowerHomogeneous`, and `DividedPowerAlgebra.symmetricTensorMap` recovers
`SymmetricPower.toSymmetricTensors`. -/
@[simp, grind =]
theorem symmetricTensorMap_toDividedPowerHomogeneous_equivHomogeneous (n : ℕ) (x : Sym[R]^n M) :
    DividedPowerAlgebra.symmetricTensorMap R M n
        (toDividedPowerHomogeneous R M n
          (TauCeti.SymmetricPower.equivHomogeneous (R := R) (M := M) n x)) =
      SymmetricPower.toSymmetricTensors R M n x :=
  LinearMap.congr_fun (symmetricTensorMap_comp_toDividedPowerHomogeneous R M n) x

end SymmetricTensorTriangle

section FreeInjectivity

variable {R M : Type*} [CommSemiring R] [IsCancelMulZero R] [CharZero R]
variable [AddCommMonoid M] [Module R M] [Module.Free R M]

/-- **Characteristic-zero injectivity of `toDividedPowerHomogeneous` on free modules.** Over any
characteristic-zero commutative semiring `R` with cancellative nonzero multiplication and any free
`R`-module `M`, `toDividedPowerHomogeneous R M n` is injective for every `n : ℕ`. -/
theorem toDividedPowerHomogeneous_injective_of_free (n : ℕ) :
    Function.Injective (toDividedPowerHomogeneous R M n) := by
  classical
  let b := Module.Free.chooseBasis R M
  let B := b.symmetricAlgebraHomogeneous n
  let P := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let Φ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n →ₗ[R] ⨂[R]^n M :=
    (DividedPowerAlgebra.toTensorPower (R := R) (M := M) n).comp (toDividedPowerHomogeneous R M n)
  have hB : ∀ w : Fin n → _,
      Φ (B (Sym.ofFn w)) = ∑ σ : Equiv.Perm (Fin n), P (w ∘ σ) := by
    intro w
    have hBs : (B (Sym.ofFn w) : SymmetricAlgebra R M) = ∏ i : Fin n, ι R M (b (w i)) := by
      rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply, Sym.coe_ofFn,
        Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
      rfl
    have hmem :
        ∏ i : Fin n, ι R M (b (w i)) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n :=
      hBs ▸ (B (Sym.ofFn w)).2
    have hBeq : B (Sym.ofFn w) = ⟨∏ i : Fin n, ι R M (b (w i)), hmem⟩ := Subtype.ext hBs
    rw [hBeq]
    simpa [Φ, P, Basis.piTensorProduct_apply, Function.comp_def] using
      toTensorPower_toDividedPowerHomogeneous_prod_ι n (fun i ↦ b (w i)) hmem
  have hcoord : ∀ (s : Sym _ n) (w : Fin n → _),
      P.repr (Φ (B s)) w =
        if Sym.ofFn w = s then
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ = w).card : R)
        else 0 := by
    intro s w
    by_cases hws : Sym.ofFn w = s
    · subst hws
      rw [ite_eq_left rfl, hB w, map_sum, Finsupp.finsetSum_apply]
      simp only [Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_boole]
    · rw [ite_eq_right hws]
      obtain ⟨u, rfl⟩ := Sym.ofFn_surjective s
      rw [hB u, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun huw ↦ hws (huw ▸ Sym.ofFn_comp_perm σ u)
  have heval : ∀ (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) (w : Fin n → _),
      P.repr (Φ z) w = B.repr z (Sym.ofFn w) *
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ = w).card : R) := by
    intro z w
    let ψ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n →ₗ[R] R :=
      (Finsupp.lapply w).comp (P.repr.toLinearMap.comp Φ)
    let χ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n →ₗ[R] R :=
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ = w).card : R) •
        (Finsupp.lapply (Sym.ofFn w)).comp B.repr.toLinearMap
    have hψχ : ψ = χ := B.ext fun s ↦ by
      simp only [ψ, χ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        LinearMap.smul_apply, smul_eq_mul, hcoord, Module.Basis.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hws : Sym.ofFn w = s
      · rw [ite_eq_left hws, ite_eq_left hws.symm]
      · rw [ite_eq_right hws, ite_eq_right (Ne.symm hws)]
    simpa only [ψ, χ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_comm] using LinearMap.congr_fun hψχ z
  intro x y hxy
  have hΦ : Φ x = Φ y := congrArg (DividedPowerAlgebra.toTensorPower n) hxy
  apply B.repr.injective
  ext s
  obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s
  have hw := congrArg (fun z ↦ P.repr z w) hΦ
  rw [heval, heval] at hw
  have hstab_ne :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ = w).card : R) ≠ 0 := by
    rw [Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact mul_right_cancel₀ hstab_ne hw

/-- **Characteristic-zero injectivity of `toDividedPowerAlgebra` on free modules.** Over any
characteristic-zero commutative semiring `R` with cancellative nonzero multiplication and any free
`R`-module `M`, `toDividedPowerAlgebra R M` is injective. -/
theorem toDividedPowerAlgebra_injective_of_free :
    Function.Injective (toDividedPowerAlgebra R M) := by
  intro x y hxy
  apply (DirectSum.decomposeLinearEquiv
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).injective
  ext n
  exact Subtype.ext_iff.mp <| toDividedPowerHomogeneous_injective_of_free n <| by
    simp only [DirectSum.decomposeLinearEquiv_apply, ← decompose_toDividedPowerAlgebra, hxy]

end FreeInjectivity

end SymmetricAlgebra

/-! ### Basis-free rational isomorphism over `ℚ`-algebras -/

namespace DividedPowerAlgebra

section RatAlgebra

variable (R M : Type*) [CommSemiring R] [Algebra ℚ R] [AddCommMonoid M] [Module R M]

private theorem inverse_factorial_smul_ι_pow_mul (n p : ℕ) (m : M) :
    Ring.inverse (n.factorial : R) • (SymmetricAlgebra.ι R M m ^ n) *
        (Ring.inverse (p.factorial : R) • (SymmetricAlgebra.ι R M m ^ p)) =
      (n + p).choose n •
        (Ring.inverse ((n + p).factorial : R) • (SymmetricAlgebra.ι R M m ^ (n + p))) := by
  rw [smul_mul_smul_comm, ← pow_add, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  congr 1
  have hmem : (n, p) ∈ Finset.antidiagonal (n + p) := Finset.mem_antidiagonal.mpr rfl
  rw [Nat.castChoose_eq (m := n + p) (k := (n, p))
    (IsUnit.natCast_factorial_of_algebra ℚ (n + p)) hmem]
  have hunit := IsUnit.natCast_factorial_of_algebra (A := R) ℚ (n + p)
  calc
    Ring.inverse (n.factorial : R) * Ring.inverse (p.factorial : R)
      = 1 * Ring.inverse (n.factorial : R) * Ring.inverse (p.factorial : R) := by rw [one_mul]
    _ = (Ring.inverse ((n + p).factorial : R) * ((n + p).factorial : R)) *
          Ring.inverse (n.factorial : R) * Ring.inverse (p.factorial : R) := by
          rw [Ring.inverse_mul_cancel _ hunit]
    _ = (((n + p).factorial : R) * Ring.inverse (n.factorial : R) *
          Ring.inverse (p.factorial : R)) * Ring.inverse ((n + p).factorial : R) := by ring

private theorem inverse_factorial_smul_ι_pow_add (n : ℕ) (u v : M) :
    Ring.inverse (n.factorial : R) • (SymmetricAlgebra.ι R M (u + v) ^ n) =
      (Finset.antidiagonal n).sum fun (k, l) ↦
        Ring.inverse (k.factorial : R) • (SymmetricAlgebra.ι R M u ^ k) *
          (Ring.inverse (l.factorial : R) • (SymmetricAlgebra.ι R M v ^ l)) := by
  rw [map_add]
  have hcomm : Commute (SymmetricAlgebra.ι R M u) (SymmetricAlgebra.ι R M v) := mul_comm _ _
  rw [hcomm.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
  dsimp only
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul R (n.choose k), smul_smul,
    Nat.castChoose_eq (m := n) (k := (k, l)) (IsUnit.natCast_factorial_of_algebra ℚ n) hkl]
  congr 1
  have hunit := IsUnit.natCast_factorial_of_algebra (A := R) ℚ n
  calc
    Ring.inverse (n.factorial : R) * ((n.factorial : R) * Ring.inverse (k.factorial : R) *
        Ring.inverse (l.factorial : R))
      = (Ring.inverse (n.factorial : R) * (n.factorial : R)) *
          (Ring.inverse (k.factorial : R) * Ring.inverse (l.factorial : R)) := by ring
    _ = Ring.inverse (k.factorial : R) * Ring.inverse (l.factorial : R) := by
          rw [Ring.inverse_mul_cancel _ hunit, one_mul]

/-- **Basis-free divided-power-to-symmetric comparison over `ℚ`-algebras.** For any commutative
`ℚ`-algebra `R` and arbitrary `R`-module `M` (with no freeness or finiteness hypothesis), the
unique `R`-algebra homomorphism $\Psi_{R, M} : \Gamma_R(M) \to \mathrm{Sym}_R(M)$ sending
$\gamma_n(m) \mapsto (n!)^{-1} \cdot \iota_{R, M}(m)^n$. -/
noncomputable def toSymmetricAlgebra : DividedPowerAlgebra R M →ₐ[R] SymmetricAlgebra R M :=
  DividedPowerAlgebra.lift'
    (f := fun nm : ℕ × M ↦ Ring.inverse (nm.1.factorial : R) •
      (SymmetricAlgebra.ι R M nm.2 ^ nm.1))
    (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [map_smul, smul_pow, smul_comm])
    (inverse_factorial_smul_ι_pow_mul R M)
    (inverse_factorial_smul_ι_pow_add R M)

/-- Explicit characterization of `DividedPowerAlgebra.toSymmetricAlgebra` on quotient classes of
`MvPolynomial (ℕ × M) R`. -/
theorem toSymmetricAlgebra_def (p : MvPolynomial (ℕ × M) R) :
    toSymmetricAlgebra R M ↑p =
      MvPolynomial.aeval
        (fun nm : ℕ × M ↦ Ring.inverse (nm.1.factorial : R) •
          (SymmetricAlgebra.ι R M nm.2 ^ nm.1)) p :=
  DividedPowerAlgebra.lift'_apply ..

variable {R M}

/-- Evaluating `DividedPowerAlgebra.toSymmetricAlgebra R M` on a divided-power generator `dp R n m`
yields `Ring.inverse (n.factorial : R) • (SymmetricAlgebra.ι R M m ^ n)`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_dp (n : ℕ) (m : M) :
    toSymmetricAlgebra R M (dp R n m) =
      Ring.inverse (n.factorial : R) • (SymmetricAlgebra.ι R M m ^ n) :=
  DividedPowerAlgebra.lift'_apply_dp ..

/-- Rational-scalar form of `DividedPowerAlgebra.toSymmetricAlgebra_dp` via `algebraMap ℚ R`. -/
theorem toSymmetricAlgebra_dp_eq_ratCast (n : ℕ) (m : M) :
    toSymmetricAlgebra R M (dp R n m) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • (SymmetricAlgebra.ι R M m ^ n) := by
  rw [toSymmetricAlgebra_dp]
  congr 1
  have hunit : IsUnit (n.factorial : R) := IsUnit.natCast_factorial_of_algebra ℚ n
  have hmul : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]
  calc
    Ring.inverse (n.factorial : R)
      = 1 * Ring.inverse (n.factorial : R) := (one_mul _).symm
    _ = (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R)) *
          Ring.inverse (n.factorial : R) := by rw [hmul]
    _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          ((n.factorial : R) * Ring.inverse (n.factorial : R)) := by rw [mul_assoc]
    _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
          rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Uniqueness of `DividedPowerAlgebra.toSymmetricAlgebra` among `R`-algebra homomorphisms agreeing
on all divided-power generators `dp R n m`. -/
theorem eq_toSymmetricAlgebra_of_apply_dp
    {g : DividedPowerAlgebra R M →ₐ[R] SymmetricAlgebra R M}
    (hg : ∀ (n : ℕ) (m : M),
      g (dp R n m) = Ring.inverse (n.factorial : R) • (SymmetricAlgebra.ι R M m ^ n)) :
    g = toSymmetricAlgebra R M :=
  DividedPowerAlgebra.algHom_ext fun n m ↦ by rw [hg, toSymmetricAlgebra_dp]

end RatAlgebra

end DividedPowerAlgebra

namespace SymmetricAlgebra

section RatAlgebraEquiv

variable (R M : Type*) [CommSemiring R] [Algebra ℚ R] [AddCommMonoid M] [Module R M]

/-- Left-inverse identity $\Psi_{R, M} \circ \Theta_{R, M} = \mathrm{id}$ over a `ℚ`-algebra. -/
@[simp, grind =]
theorem toSymmetricAlgebra_comp_toDividedPowerAlgebra :
    (DividedPowerAlgebra.toSymmetricAlgebra R M).comp (toDividedPowerAlgebra R M) =
      AlgHom.id R (SymmetricAlgebra R M) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  simp

/-- Right-inverse identity $\Theta_{R, M} \circ \Psi_{R, M} = \mathrm{id}$ over a `ℚ`-algebra. -/
@[simp, grind =]
theorem toDividedPowerAlgebra_comp_toSymmetricAlgebra :
    (toDividedPowerAlgebra R M).comp (DividedPowerAlgebra.toSymmetricAlgebra R M) =
      AlgHom.id R (DividedPowerAlgebra R M) := by
  refine DividedPowerAlgebra.algHom_ext fun n m ↦ ?_
  simp only [AlgHom.comp_apply, DividedPowerAlgebra.toSymmetricAlgebra_dp, map_smul,
    toDividedPowerAlgebra_ι_pow, ← Nat.cast_smul_eq_nsmul R, smul_smul, AlgHom.id_apply]
  rw [Ring.inverse_mul_cancel _ (IsUnit.natCast_factorial_of_algebra ℚ n), one_smul]

variable {R M} in
/-- Pointwise left-inverse identity: `DividedPowerAlgebra.toSymmetricAlgebra R M` cancels
`toDividedPowerAlgebra R M`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_toDividedPowerAlgebra (p : SymmetricAlgebra R M) :
    DividedPowerAlgebra.toSymmetricAlgebra R M (toDividedPowerAlgebra R M p) = p :=
  AlgHom.congr_fun (toSymmetricAlgebra_comp_toDividedPowerAlgebra R M) p

variable {R M} in
/-- Pointwise right-inverse identity: `toDividedPowerAlgebra R M` cancels
`DividedPowerAlgebra.toSymmetricAlgebra R M`. -/
@[simp, grind =]
theorem toDividedPowerAlgebra_toSymmetricAlgebra (z : DividedPowerAlgebra R M) :
    toDividedPowerAlgebra R M (DividedPowerAlgebra.toSymmetricAlgebra R M z) = z :=
  AlgHom.congr_fun (toDividedPowerAlgebra_comp_toSymmetricAlgebra R M) z

/-- **Basis-free isomorphism `Sym_R(M) ≃ₐ[R] Γ_R(M)` over `ℚ`-algebras.** For any commutative
`ℚ`-algebra `R` and arbitrary `R`-module `M` (with no freeness or finiteness assumption), the
canonical `R`-algebra equivalence between `SymmetricAlgebra R M` and `DividedPowerAlgebra R M`. -/
noncomputable def equivDividedPowerAlgebra :
    SymmetricAlgebra R M ≃ₐ[R] DividedPowerAlgebra R M :=
  AlgEquiv.ofAlgHom (toDividedPowerAlgebra R M) (DividedPowerAlgebra.toSymmetricAlgebra R M)
    (toDividedPowerAlgebra_comp_toSymmetricAlgebra R M)
    (toSymmetricAlgebra_comp_toDividedPowerAlgebra R M)

/-- Explicit definition of `SymmetricAlgebra.equivDividedPowerAlgebra` via `AlgEquiv.ofAlgHom`. -/
theorem equivDividedPowerAlgebra_def :
    equivDividedPowerAlgebra R M =
      AlgEquiv.ofAlgHom (toDividedPowerAlgebra R M) (DividedPowerAlgebra.toSymmetricAlgebra R M)
        (toDividedPowerAlgebra_comp_toSymmetricAlgebra R M)
        (toSymmetricAlgebra_comp_toDividedPowerAlgebra R M) := by
  rfl

variable {R M}

variable (R M) in
/-- The underlying `R`-algebra homomorphism of `equivDividedPowerAlgebra R M` is
`toDividedPowerAlgebra R M`. -/
@[simp, grind =]
theorem equivDividedPowerAlgebra_toAlgHom :
    (equivDividedPowerAlgebra R M).toAlgHom = toDividedPowerAlgebra R M := by
  rfl

/-- Applying `equivDividedPowerAlgebra R M` agrees with `toDividedPowerAlgebra R M`. -/
@[simp, grind =]
theorem equivDividedPowerAlgebra_apply (p : SymmetricAlgebra R M) :
    equivDividedPowerAlgebra R M p = toDividedPowerAlgebra R M p := by
  rfl

/-- Applying `equivDividedPowerAlgebra R M` to a generator `ι R M m` yields `dp R 1 m`. -/
@[grind =]
theorem equivDividedPowerAlgebra_ι (m : M) :
    equivDividedPowerAlgebra R M (ι R M m) = DividedPowerAlgebra.dp R 1 m :=
  toDividedPowerAlgebra_ι m

variable (R M) in
/-- The underlying `R`-algebra homomorphism of `(equivDividedPowerAlgebra R M).symm` is
`DividedPowerAlgebra.toSymmetricAlgebra R M`. -/
@[simp, grind =]
theorem equivDividedPowerAlgebra_symm_toAlgHom :
    (equivDividedPowerAlgebra R M).symm.toAlgHom = DividedPowerAlgebra.toSymmetricAlgebra R M := by
  rfl

/-- Applying `(equivDividedPowerAlgebra R M).symm` agrees with
`DividedPowerAlgebra.toSymmetricAlgebra R M`. -/
@[simp, grind =]
theorem equivDividedPowerAlgebra_symm_apply (z : DividedPowerAlgebra R M) :
    (equivDividedPowerAlgebra R M).symm z = DividedPowerAlgebra.toSymmetricAlgebra R M z := by
  rfl

/-- Applying `(equivDividedPowerAlgebra R M).symm` to `dp R n m` yields
`Ring.inverse (n.factorial : R) • (ι R M m ^ n)`. -/
@[grind =]
theorem equivDividedPowerAlgebra_symm_dp (n : ℕ) (m : M) :
    (equivDividedPowerAlgebra R M).symm (DividedPowerAlgebra.dp R n m) =
      Ring.inverse (n.factorial : R) • (ι R M m ^ n) :=
  DividedPowerAlgebra.toSymmetricAlgebra_dp n m

end RatAlgebraEquiv

/-! ### Sharpness over `ℤ` and over `ZMod 2` -/

section Sharpness

/-- Over `R = ℤ` and `M = ℤ`, `toDividedPowerAlgebra ℤ ℤ` is injective. -/
theorem toDividedPowerAlgebra_int_injective :
    Function.Injective (toDividedPowerAlgebra ℤ ℤ) :=
  toDividedPowerAlgebra_injective_of_free

/-- Over `ℤ`, `dp ℤ 2 1` does not belong to `Set.range (toDividedPowerAlgebra ℤ ℤ)`. -/
theorem dp_two_one_notMem_range_toDividedPowerAlgebra_int :
    DividedPowerAlgebra.dp ℤ 2 (1 : ℤ) ∉ Set.range (toDividedPowerAlgebra ℤ ℤ) := by
  let g := MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ
  let φ : DividedPowerAlgebra.homogeneousSubmodule (R := ℤ) (M := ℤ) 2 →ₗ[ℤ] ℤ :=
    (PiTensorProduct.lift g).comp (DividedPowerAlgebra.toTensorPower (R := ℤ) (M := ℤ) 2)
  have hEven : ∀ x : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ ℤ 2,
      φ (toDividedPowerHomogeneous ℤ ℤ 2 x) ∈ Ideal.span {(2 : ℤ)} := by
    intro x
    obtain ⟨y, rfl⟩ :=
      (TauCeti.SymmetricPower.equivHomogeneous (R := ℤ) (M := ℤ) 2).surjective x
    refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
      (φ.comp ((toDividedPowerHomogeneous ℤ ℤ 2).comp
        (TauCeti.SymmetricPower.equivHomogeneous (R := ℤ) (M := ℤ) 2).toLinearMap))
      (Ideal.span {(2 : ℤ)}) (fun m ↦ ?_) y
    have hm :
        ∏ i : Fin 2, ι ℤ ℤ (m i) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ ℤ 2 := by
      simpa only [TauCeti.SymmetricPower.toSymmetricAlgebra_tprod] using
        TauCeti.SymmetricPower.toSymmetricAlgebra_mem_homogeneousSubmodule
          ℤ ℤ 2 (⨂ₛ[ℤ] i, m i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, φ,
      TauCeti.SymmetricPower.equivHomogeneous_tprod,
      toTensorPower_toDividedPowerHomogeneous_prod_ι 2 m hm, map_sum, PiTensorProduct.lift.tprod,
      g, MultilinearMap.mkPiAlgebra_apply]
    have hconst : ∀ σ : Equiv.Perm (Fin 2), (∏ i : Fin 2, m (σ i)) = ∏ i : Fin 2, m i :=
      fun σ ↦ Equiv.prod_comp σ m
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact Ideal.mem_span_singleton.mpr ⟨∏ i : Fin 2, m i, by simp [two_mul]⟩
  rintro ⟨p, hp⟩
  have hcomp := congrArg (fun z ↦
    DirectSum.decompose (DividedPowerAlgebra.homogeneousSubmodule (R := ℤ) (M := ℤ)) z 2) hp
  rw [decompose_toDividedPowerAlgebra, DividedPowerAlgebra.decompose_dp,
    DirectSum.of_eq_same] at hcomp
  have h1 := hcomp ▸ hEven (DirectSum.decompose
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ ℤ) p 2)
  have hφ1 : φ ⟨DividedPowerAlgebra.dp ℤ 2 1,
      DividedPowerAlgebra.dp_mem_homogeneousSubmodule 2 1⟩ = 1 := by simp [φ, g]
  rw [hφ1, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  omega

/-- Over `R = ℤ` and `M = ℤ`, `toDividedPowerAlgebra ℤ ℤ` is not surjective, showing that
`[Algebra ℚ R]` in `SymmetricAlgebra.equivDividedPowerAlgebra` is sharp. -/
theorem not_surjective_toDividedPowerAlgebra_int :
    ¬ Function.Surjective (toDividedPowerAlgebra ℤ ℤ) :=
  fun hsurj ↦ dp_two_one_notMem_range_toDividedPowerAlgebra_int (hsurj _)

/-- In `SymmetricAlgebra (ZMod 2) (ZMod 2)`, `(ι (ZMod 2) (ZMod 2) 1) ^ 2` is nonzero. -/
theorem ι_zmod_two_one_sq_ne_zero :
    (ι (ZMod 2) (ZMod 2) 1) ^ 2 ≠ 0 := by
  let ev : SymmetricAlgebra (ZMod 2) (ZMod 2) →ₐ[ZMod 2] ZMod 2 :=
    SymmetricAlgebra.lift (LinearMap.id (R := ZMod 2) (M := ZMod 2))
  intro h
  have h1 : ev ((ι (ZMod 2) (ZMod 2) 1) ^ 2) = 1 := by simp [ev]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Over `ZMod 2`, `toDividedPowerAlgebra` annihilates `(ι (ZMod 2) (ZMod 2) 1) ^ 2`. -/
@[grind =]
theorem toDividedPowerAlgebra_zmod_two_ι_one_sq :
    toDividedPowerAlgebra (ZMod 2) (ZMod 2) ((ι (ZMod 2) (ZMod 2) 1) ^ 2) = 0 := by
  rw [toDividedPowerAlgebra_ι_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have h2 : ((Nat.factorial 2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

/-- Over `R = ZMod 2` and `M = ZMod 2`, `toDividedPowerAlgebra (ZMod 2) (ZMod 2)` is not injective,
showing that `[CharZero R]` in `SymmetricAlgebra.toDividedPowerAlgebra_injective_of_free` is
sharp. -/
theorem not_injective_toDividedPowerAlgebra_zmod_two :
    ¬ Function.Injective (toDividedPowerAlgebra (ZMod 2) (ZMod 2)) :=
  fun hinj ↦ ι_zmod_two_one_sq_ne_zero
    (hinj (toDividedPowerAlgebra_zmod_two_ι_one_sq.trans (map_zero _).symm))

/-- Over `R = ZMod 2` and `M = ZMod 2`, `dp (ZMod 2) 2 1` does not lie in the image of
`toDividedPowerAlgebra (ZMod 2) (ZMod 2)`. -/
theorem dp_two_one_notMem_range_toDividedPowerAlgebra_zmod_two :
    DividedPowerAlgebra.dp (ZMod 2) 2 (1 : ZMod 2) ∉
      Set.range (toDividedPowerAlgebra (ZMod 2) (ZMod 2)) := by
  obtain ⟨f, hf⟩ := DividedPowerAlgebra.exists_algHom_trivSqZeroExt_dp
  rintro ⟨p, hp⟩
  have hzero : f.comp (toDividedPowerAlgebra (ZMod 2) (ZMod 2)) =
      (Algebra.ofId (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2))).comp algebraMapInv := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
    simp [hf, algebraMapInv_ι]
  have hval := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hzero p)
  simp [hp, hf, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl] at hval

/-- Over `R = ZMod 2` and `M = ZMod 2`, `toDividedPowerAlgebra (ZMod 2) (ZMod 2)` is not
surjective. -/
theorem not_surjective_toDividedPowerAlgebra_zmod_two :
    ¬ Function.Surjective (toDividedPowerAlgebra (ZMod 2) (ZMod 2)) :=
  fun hsurj ↦ dp_two_one_notMem_range_toDividedPowerAlgebra_zmod_two (hsurj _)

end Sharpness

end SymmetricAlgebra

end
