module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.Chow.Basic

/-!
# Grothendieck Projective Bundle Algebras, Leray–Hirsch Modules, and Segre Classes

This module develops Grothendieck's projective bundle algebra $A_c = R[X]/(P_c(X))$ associated to a
Chern class family $c \in R^r$, its free $R$-basis $(1, \xi_c, \dots, \xi_c^{r-1})$ and Leray–Hirsch
module isomorphism $M^r \simeq_R A_c \otimes_R M$, formal power series Segre classes $s_n(c)$ and
Fulton's relative pushforward formula $\pi_*(\xi_c^{r - 1 + n}) = (-1)^n s_n(c)$, line-bundle twist
identities $c \otimes 0 = c$ and $(c \otimes l_1) \otimes l_2 = c \otimes (l_1 + l_2)$ together with
canonical $R$-algebra isomorphisms $A_{c \otimes l} \simeq_{\mathrm{Alg}} A_c$ preserving $\pi_*$,
the rank-two specialization, and scheme-grounded Leray–Hirsch decompositions on
`TauCeti.AlgebraicGeometry.Chow.ChowGroup` for locally Noetherian schemes and one-point bases such
as $\mathrm{Spec}(K)$.

## Main declarations

* `grothendieckChernPoly`, `tautologicalClass`, `grothendieckCoordEquiv`, `grothendieckBasis`,
  `lerayHirschEquiv`, `relPushforward`: Grothendieck's monic Chern polynomial $P_c(X)$,
  tautological class $\xi_c$, coordinate isomorphism $A_c \simeq_R R^r$, Leray–Hirsch module
  isomorphism $M^r \simeq_R A_c \otimes_R M$, and top-degree relative pushforward $\pi_*$.
* `dualChern`, `totalChernSeries`, `totalSegreSeries`, `segreClass`,
  `relPushforward_dualChern_pow_eq_segreClass`, `relPushforward_pow_eq_signed_segreClass`: dual
  Chern families, inverse power series Segre classes, recurrence relations, and Fulton's Segre
  pushforward identity.
* `twistChern`, `twistChern_zero`, `grothendieckChernPoly_twistChern`, `twistChern_twistChern`,
  `twistGrothendieckAlgEquiv`, `relPushforward_twistGrothendieckAlgEquiv`: twisted Chern families
  $c \otimes l$, shifted polynomial identity $P_{c \otimes l}(X) = P_c(X - l)$, additive action
  laws, canonical $R$-algebra isomorphism $A_{c \otimes l} \simeq_{\mathrm{Alg}} A_c$, and trace
  invariance of $\pi_*$.
* `chowLerayHirschEquiv`, `chowGrothendieckEquivOfUnique`, `specFieldChowGrothendieckEquiv`:
  canonical Leray–Hirsch isomorphism on `TauCeti.AlgebraicGeometry.Chow.ChowGroup` for any locally
  Noetherian scheme $X$ and explicit identification of $\mathrm{CH}_0(X)^r$ with $A_c$ over
  one-point locally Noetherian schemes and $\mathrm{Spec}(K)$.
-/

public section

namespace AlgebraicGeometry.ProjectiveBundle

section GrothendieckRing

open Polynomial TensorProduct

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Monic Grothendieck Chern polynomial
$P_c(X) = X^r + \sum_{k=0}^{r-1} (-1)^{k+1} c_k X^{r - 1 - k} \in R[X]$ associated to a Chern class
family $c : \mathrm{Fin}\, r \to R$. -/
noncomputable def grothendieckChernPoly (c : Fin r → R) : R[X] :=
  X ^ r + ∑ k : Fin r, C ((-1 : R) ^ ((k : ℕ) + 1) * c k) * X ^ (r - 1 - (k : ℕ))

/-- Unfolding lemma for the Grothendieck Chern polynomial `grothendieckChernPoly c`. -/
lemma grothendieckChernPoly_def (c : Fin r → R) :
    grothendieckChernPoly c =
      X ^ r + ∑ k : Fin r, C ((-1 : R) ^ ((k : ℕ) + 1) * c k) * X ^ (r - 1 - (k : ℕ)) := by rfl

/-- Ascending-degree expansion
$P_c(X) = X^r + \sum_{i=0}^{r-1} (-1)^{r - i} c_{r - 1 - i} X^i$ obtained by reversing the index
order on $\mathrm{Fin}\, r$. -/
lemma grothendieckChernPoly_eq_sum_rev (c : Fin r → R) :
    grothendieckChernPoly c =
      X ^ r + ∑ i : Fin r, C ((-1 : R) ^ (r - (i : ℕ)) * c i.rev) * X ^ (i : ℕ) := by
  rw [grothendieckChernPoly_def]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (i.rev : ℕ) + 1 = r - (i : ℕ) := by have := Fin.val_rev i; omega
  have h2 : r - 1 - (i.rev : ℕ) = (i : ℕ) := by have := Fin.val_rev i; omega
  simp only [Fin.revPerm_apply, h1, h2]

/-- The Grothendieck Chern polynomial $P_c(X)$ is monic over any commutative ring $R$. -/
theorem monic_grothendieckChernPoly (c : Fin r → R) : (grothendieckChernPoly c).Monic := by
  rw [grothendieckChernPoly_eq_sum_rev]
  exact monic_X_pow_add (degree_sum_fin_lt _)

/-- Over a nontrivial commutative ring $R$, $P_c(X)$ has polynomial degree $r$. -/
theorem degree_grothendieckChernPoly [Nontrivial R] (c : Fin r → R) :
    (grothendieckChernPoly c).degree = r := by
  rw [grothendieckChernPoly_eq_sum_rev]
  have hlt := degree_sum_fin_lt (fun i : Fin r ↦ (-1 : R) ^ (r - (i : ℕ)) * c i.rev)
  rw [← degree_X_pow (R := R) r] at hlt
  exact (degree_add_eq_left_of_degree_lt hlt).trans (degree_X_pow r)

/-- Over a nontrivial commutative ring $R$, $P_c(X)$ has `Polynomial.natDegree` equal to $r$. -/
@[simp, grind =] theorem natDegree_grothendieckChernPoly [Nontrivial R] (c : Fin r → R) :
    (grothendieckChernPoly c).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_grothendieckChernPoly c)

/-- Coefficient identity for the Grothendieck Chern polynomial strictly below degree $r$. -/
lemma coeff_grothendieckChernPoly_lt (c : Fin r → R) {n : ℕ} (hn : n < r) :
    (grothendieckChernPoly c).coeff n = (-1 : R) ^ (r - n) * c (⟨n, hn⟩ : Fin r).rev := by
  rw [grothendieckChernPoly_eq_sum_rev, coeff_add, coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hn), zero_add, finsetSum_coeff,
    Finset.sum_eq_single ⟨n, hn⟩]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro i _ hi
    have hval : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hval, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Leading coefficient of the Grothendieck Chern polynomial in degree $r$. -/
@[simp, grind =] lemma coeff_grothendieckChernPoly_self (c : Fin r → R) :
    (grothendieckChernPoly c).coeff r = 1 := by
  rw [grothendieckChernPoly_def, coeff_add, coeff_X_pow_self, finsetSum_coeff,
    Finset.sum_eq_zero fun k _ ↦ by
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero],
    add_zero]

/-- Vanishing of the coefficients of the Grothendieck Chern polynomial strictly above degree $r$. -/
lemma coeff_grothendieckChernPoly_of_gt (c : Fin r → R) {n : ℕ} (hn : r < n) :
    (grothendieckChernPoly c).coeff n = 0 := by
  rw [grothendieckChernPoly_def, coeff_add, coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hn), zero_add, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]

/-- A Chern class family $c : \mathrm{Fin}\, r \to R$ is uniquely determined by its Grothendieck
Chern polynomial $P_c(X)$. -/
theorem grothendieckChernPoly_injective :
    Function.Injective (grothendieckChernPoly (R := R) (r := r)) := by
  intro c₁ c₂ hpoly
  ext k
  have hn : (k.rev : ℕ) < r := k.rev.isLt
  have hcoeff : (grothendieckChernPoly c₁).coeff (k.rev : ℕ) =
      (grothendieckChernPoly c₂).coeff (k.rev : ℕ) := congr_arg (fun p ↦ p.coeff (k.rev : ℕ)) hpoly
  rw [coeff_grothendieckChernPoly_lt c₁ hn, coeff_grothendieckChernPoly_lt c₂ hn,
    Fin.eta, Fin.rev_rev] at hcoeff
  have hmul := congr_arg (fun x : R ↦ (-1 : R) ^ (r - (k.rev : ℕ)) * x) hcoeff
  simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using hmul

/-- Two Chern class families have equal Grothendieck Chern polynomials iff they are equal. -/
@[simp, grind =] lemma grothendieckChernPoly_inj {c₁ c₂ : Fin r → R} :
    grothendieckChernPoly c₁ = grothendieckChernPoly c₂ ↔ c₁ = c₂ :=
  grothendieckChernPoly_injective.eq_iff

/-- Tautological hyperplane class $\xi_c = [X]$ in the Grothendieck quotient algebra
$\mathrm{AdjoinRoot}(P_c)$. -/
noncomputable def tautologicalClass (c : Fin r → R) : AdjoinRoot (grothendieckChernPoly c) :=
  AdjoinRoot.root (grothendieckChernPoly c)

/-- Unfolding lemma identifying `tautologicalClass c` with
`AdjoinRoot.root (grothendieckChernPoly c)`. -/
lemma tautologicalClass_def (c : Fin r → R) :
    tautologicalClass c = AdjoinRoot.root (grothendieckChernPoly c) := by rfl

/-- Grothendieck's relation $\xi_c^r + \sum_{k=0}^{r-1} (-1)^{k+1} c_k \xi_c^{r - 1 - k} = 0$ in
$\mathrm{AdjoinRoot}(P_c)$. -/
theorem grothendieck_relation (c : Fin r → R) :
    tautologicalClass c ^ r + ∑ k : Fin r,
      AdjoinRoot.of (grothendieckChernPoly c) ((-1 : R) ^ ((k : ℕ) + 1) * c k) *
        tautologicalClass c ^ (r - 1 - (k : ℕ)) = 0 := by
  have hmk : AdjoinRoot.mk (grothendieckChernPoly c) (grothendieckChernPoly c) = 0 :=
    AdjoinRoot.mk_self
  conv at hmk => lhs; arg 2; rw [grothendieckChernPoly_def]
  simpa only [map_add, map_pow, map_sum, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← tautologicalClass_def] using hmk

/-- Canonical $R$-linear coordinate equivalence $\mathrm{AdjoinRoot}(P_c) \simeq_R (R^r)$ extracting
Euclidean remainder coefficients modulo the monic polynomial $P_c(X)$. -/
noncomputable def grothendieckCoordEquiv (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly c) ≃ₗ[R] (Fin r → R) where
  toFun f i := (AdjoinRoot.modByMonicHom (monic_grothendieckChernPoly c) f).coeff i
  invFun w := AdjoinRoot.mk (grothendieckChernPoly c) (∑ i : Fin r, monomial i (w i))
  map_add' f₁ f₂ := funext fun i ↦ by simp
  map_smul' a f := funext fun i ↦ by simp
  left_inv f := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
    dsimp only
    have hpb := (AdjoinRoot.powerBasisAux' (monic_grothendieckChernPoly c)).repr.symm_apply_apply f
    rw [AdjoinRoot.powerBasisAux'_repr_symm_apply] at hpb
    simp only [AdjoinRoot.powerBasisAux'_repr_apply_to_fun] at hpb
    have hsum : (∑ i : Fin r, monomial (i : ℕ)
          ((AdjoinRoot.modByMonicHom (monic_grothendieckChernPoly c) f).coeff i)) =
        ∑ i : Fin (grothendieckChernPoly c).natDegree, monomial (i : ℕ)
          ((AdjoinRoot.modByMonicHom (monic_grothendieckChernPoly c) f).coeff i) := by
      rw [← Equiv.sum_comp (finCongr (natDegree_grothendieckChernPoly c))]
      rfl
    rw [hsum]
    exact hpb
  right_inv w := funext fun i ↦ by
    nontriviality R
    simp only [AdjoinRoot.modByMonicHom_mk]
    have hlt : (∑ j : Fin r, monomial (j : ℕ) (w j)).degree < (grothendieckChernPoly c).degree := by
      simp_rw [← C_mul_X_pow_eq_monomial]
      rw [degree_grothendieckChernPoly]
      exact degree_sum_fin_lt _
    rw [(modByMonic_eq_self_iff (monic_grothendieckChernPoly c)).mpr hlt, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- Forward evaluation of `grothendieckCoordEquiv` as the $i$-th remainder coefficient. -/
@[simp, grind =] lemma grothendieckCoordEquiv_apply (c : Fin r → R)
    (f : AdjoinRoot (grothendieckChernPoly c)) (i : Fin r) :
    grothendieckCoordEquiv c f i =
      (AdjoinRoot.modByMonicHom (monic_grothendieckChernPoly c) f).coeff i := by rfl

/-- Inverse evaluation of `grothendieckCoordEquiv` as $\sum_{i=0}^{r-1} w_i \xi_c^i$. -/
@[simp, grind =] lemma grothendieckCoordEquiv_symm_apply (c : Fin r → R) (w : Fin r → R) :
    (grothendieckCoordEquiv c).symm w = ∑ i : Fin r, w i • tautologicalClass c ^ (i : ℕ) := by
  dsimp only [grothendieckCoordEquiv, LinearEquiv.coe_symm_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_X_eq_monomial, ← AdjoinRoot.smul_mk, map_pow, AdjoinRoot.mk_X, tautologicalClass_def]

/-- Over a nontrivial commutative ring $R$ with $r \ge 1$, the Grothendieck projective bundle
algebra $\mathrm{AdjoinRoot}(P_c)$ is nontrivial. -/
instance instNontrivialGrothendieckRing [Nontrivial R] [NeZero r] (c : Fin r → R) :
    Nontrivial (AdjoinRoot (grothendieckChernPoly c)) := by
  have : Nonempty (Fin r) := ⟨⟨0, NeZero.pos r⟩⟩
  exact (grothendieckCoordEquiv c).toEquiv.nontrivial

/-- Free $R$-basis $(1, \xi_c, \dots, \xi_c^{r-1})$ of $\mathrm{AdjoinRoot}(P_c)$. -/
noncomputable def grothendieckBasis (c : Fin r → R) :
    Module.Basis (Fin r) R (AdjoinRoot (grothendieckChernPoly c)) :=
  Module.Basis.ofEquivFun (grothendieckCoordEquiv c)

/-- Unfolding lemma expressing `grothendieckBasis c` via `grothendieckCoordEquiv c`. -/
lemma grothendieckBasis_def (c : Fin r → R) :
    grothendieckBasis c = Module.Basis.ofEquivFun (grothendieckCoordEquiv c) := by rfl

/-- The $i$-th basis vector of `grothendieckBasis` is the tautological power $\xi_c^i$. -/
@[simp, grind =] lemma grothendieckBasis_apply (c : Fin r → R) (i : Fin r) :
    grothendieckBasis c i = tautologicalClass c ^ (i : ℕ) := by
  rw [grothendieckBasis_def, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [grothendieckCoordEquiv_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Canonical Leray–Hirsch $R$-linear isomorphism
$(M^r) \simeq_R \mathrm{AdjoinRoot}(P_c) \otimes_R M$ for any $R$-module $M$. -/
noncomputable def lerayHirschEquiv (c : Fin r → R) (M : Type*) [AddCommGroup M] [Module R M] :
    (Fin r → M) ≃ₗ[R] (AdjoinRoot (grothendieckChernPoly c) ⊗[R] M) :=
  (TensorProduct.piScalarRight R R M (Fin r)).symm.trans
    (((grothendieckCoordEquiv c).symm.lTensor M).trans
      (TensorProduct.comm R M (AdjoinRoot (grothendieckChernPoly c))))

/-- Unfolding lemma for the Leray–Hirsch linear equivalence `lerayHirschEquiv c M`. -/
lemma lerayHirschEquiv_def (c : Fin r → R) (M : Type*) [AddCommGroup M] [Module R M] :
    lerayHirschEquiv c M =
      (TensorProduct.piScalarRight R R M (Fin r)).symm.trans
        (((grothendieckCoordEquiv c).symm.lTensor M).trans
          (TensorProduct.comm R M (AdjoinRoot (grothendieckChernPoly c)))) := by rfl

/-- Forward evaluation of `lerayHirschEquiv` sending
$m \mapsto \sum_{i=0}^{r-1} \xi_c^i \otimes m_i$. -/
@[simp, grind =] lemma lerayHirschEquiv_apply (c : Fin r → R) {M : Type*} [AddCommGroup M]
    [Module R M] (m : Fin r → M) :
    lerayHirschEquiv c M m = ∑ i : Fin r, (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[R] m i := by
  have hm : m = ∑ i : Fin r, Pi.single i (m i) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hm]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [lerayHirschEquiv_def, LinearEquiv.trans_apply,
    TensorProduct.piScalarRight_symm_single, LinearEquiv.lTensor_tmul,
    grothendieckCoordEquiv_symm_apply, TensorProduct.comm_tmul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Inverse evaluation of `lerayHirschEquiv` on pure tensors $z \otimes m$. -/
@[simp, grind =] lemma lerayHirschEquiv_symm_tmul (c : Fin r → R) {M : Type*} [AddCommGroup M]
    [Module R M] (z : AdjoinRoot (grothendieckChernPoly c)) (m : M) (i : Fin r) :
    (lerayHirschEquiv c M).symm (z ⊗ₜ[R] m) i = grothendieckCoordEquiv c z i • m := by
  simp [lerayHirschEquiv_def]

/-- Relative pushforward functional $\pi_* : \mathrm{AdjoinRoot}(P_c) \to_R R$ ($r \ge 1$)
extracting the top Leray–Hirsch coefficient of $\xi_c^{r-1}$. -/
noncomputable def relPushforward [NeZero r] (c : Fin r → R) :
    AdjoinRoot (grothendieckChernPoly c) →ₗ[R] R :=
  LinearMap.proj ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ ∘ₗ
    (grothendieckCoordEquiv c).toLinearMap

/-- Unfolding lemma for the relative pushforward functional `relPushforward c`. -/
lemma relPushforward_def [NeZero r] (c : Fin r → R) :
    relPushforward c =
      LinearMap.proj ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ ∘ₗ
        (grothendieckCoordEquiv c).toLinearMap := by rfl

/-- Evaluation of `relPushforward c` as the top `(r - 1)`-th Leray–Hirsch coordinate. -/
lemma relPushforward_apply [NeZero r] (c : Fin r → R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    relPushforward c z =
      grothendieckCoordEquiv c z ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ := by rfl

/-- Strictly below the fibre dimension $r - 1$, $\pi_*(\xi_c^i) = 0$. -/
theorem relPushforward_tautologicalClass_pow_of_lt [NeZero r] (c : Fin r → R) {i : ℕ}
    (hi : i < r - 1) : relPushforward c (tautologicalClass c ^ i) = 0 := by
  let idx : Fin r := ⟨i, lt_of_lt_of_le hi (Nat.sub_le r 1)⟩
  have hne : (⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ : Fin r) ≠ idx :=
    Fin.ne_of_val_ne (ne_of_gt hi)
  rw [← grothendieckBasis_apply c idx, grothendieckBasis_def, Module.Basis.coe_ofEquivFun,
    relPushforward_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]

/-- At the fibre dimension $r - 1$, $\pi_*(\xi_c^{r-1}) = 1$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_pow_pred [NeZero r] (c : Fin r → R) :
    relPushforward c (tautologicalClass c ^ (r - 1)) = 1 := by
  let idx : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
  rw [← grothendieckBasis_apply c idx, grothendieckBasis_def, Module.Basis.coe_ofEquivFun,
    relPushforward_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_same]

end GrothendieckRing

section SegreSeries

open Polynomial

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Dual Chern class family $(c^\vee)_k = (-1)^{k+1} c_k$ ($0 \le k < r$). -/
def dualChern (c : Fin r → R) : Fin r → R :=
  fun k ↦ (-1 : R) ^ ((k : ℕ) + 1) * c k

/-- Unfolding lemma for the dual Chern class family `dualChern c`. -/
lemma dualChern_def (c : Fin r → R) :
    dualChern c = fun k : Fin r ↦ (-1 : R) ^ ((k : ℕ) + 1) * c k := by rfl

/-- Coordinatewise evaluation of `dualChern`. -/
@[simp, grind =] lemma dualChern_apply (c : Fin r → R) (k : Fin r) :
    dualChern c k = (-1 : R) ^ ((k : ℕ) + 1) * c k := by rfl

/-- Involution identity $(c^\vee)^\vee = c$ for dual Chern class families. -/
@[simp, grind =] theorem dualChern_dualChern (c : Fin r → R) : dualChern (dualChern c) = c := by
  ext k
  rw [dualChern_apply, dualChern_apply, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- Total Chern formal power series $C_c(t) = 1 + \sum_{k=0}^{r-1} c_k t^{k+1} \in R[\![t]\!]$. -/
noncomputable def totalChernSeries (c : Fin r → R) : PowerSeries R :=
  1 + ∑ k : Fin r, PowerSeries.C (c k) * PowerSeries.X ^ ((k : ℕ) + 1)

/-- Unfolding lemma for the total Chern formal power series `totalChernSeries c`. -/
lemma totalChernSeries_def (c : Fin r → R) :
    totalChernSeries c =
      1 + ∑ k : Fin r, PowerSeries.C (c k) * PowerSeries.X ^ ((k : ℕ) + 1) := by rfl

/-- The constant coefficient of the total Chern power series $C_c(t)$ is $1$. -/
@[simp, grind =] lemma constantCoeff_totalChernSeries (c : Fin r → R) :
    PowerSeries.constantCoeff (totalChernSeries c) = 1 := by
  simp [totalChernSeries_def]

/-- Total Segre formal power series $S_c(t) = C_c(t)^{-1} \in R[\![t]\!]$. -/
noncomputable def totalSegreSeries (c : Fin r → R) : PowerSeries R :=
  PowerSeries.invOfUnit (totalChernSeries c) 1

/-- Unfolding lemma expressing `totalSegreSeries c` as the power-series inverse of
`totalChernSeries c`. -/
lemma totalSegreSeries_def (c : Fin r → R) :
    totalSegreSeries c = PowerSeries.invOfUnit (totalChernSeries c) 1 := by rfl

/-- The $n$-th Segre class $s_n(c) \in R$, defined as the $t^n$-coefficient of $S_c(t)$. -/
noncomputable def segreClass (c : Fin r → R) (n : ℕ) : R :=
  PowerSeries.coeff n (totalSegreSeries c)

/-- Unfolding lemma identifying `segreClass c n` with the $t^n$-coefficient of
`totalSegreSeries c`. -/
lemma segreClass_def (c : Fin r → R) (n : ℕ) :
    segreClass c n = PowerSeries.coeff n (totalSegreSeries c) := by rfl

/-- Right multiplicative inverse identity $C_c(t) S_c(t) = 1$ in $R[\![t]\!]$. -/
@[simp, grind =] theorem totalChernSeries_mul_totalSegreSeries (c : Fin r → R) :
    totalChernSeries c * totalSegreSeries c = 1 := by
  rw [totalSegreSeries_def]
  exact PowerSeries.mul_invOfUnit (totalChernSeries c) 1 (constantCoeff_totalChernSeries c)

/-- Left multiplicative inverse identity $S_c(t) C_c(t) = 1$ in $R[\![t]\!]$. -/
@[simp, grind =] theorem totalSegreSeries_mul_totalChernSeries (c : Fin r → R) :
    totalSegreSeries c * totalChernSeries c = 1 := by
  rw [mul_comm, totalChernSeries_mul_totalSegreSeries]

/-- Zeroth Segre class $s_0(c) = 1$. -/
@[simp, grind =] theorem segreClass_zero (c : Fin r → R) : segreClass c 0 = 1 := by
  have h := congr_arg PowerSeries.constantCoeff (totalChernSeries_mul_totalSegreSeries c)
  rw [map_mul, constantCoeff_totalChernSeries, one_mul, map_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff, ← segreClass_def] at h
  exact h

/-- Fundamental recurrence $s_{n+1}(c) + \sum_{k \le n} c_k s_{n - k}(c) = 0$ for Segre classes. -/
theorem segreClass_succ_add_sum (c : Fin r → R) (n : ℕ) :
    segreClass c (n + 1) +
      ∑ k : Fin r, (if (k : ℕ) ≤ n then c k * segreClass c (n - (k : ℕ)) else 0) = 0 := by
  have h0 : PowerSeries.coeff (n + 1) (totalChernSeries c * totalSegreSeries c) = 0 := by
    rw [totalChernSeries_mul_totalSegreSeries, PowerSeries.coeff_one]; simp
  calc
    segreClass c (n + 1) +
        ∑ k : Fin r, (if (k : ℕ) ≤ n then c k * segreClass c (n - (k : ℕ)) else 0) =
      PowerSeries.coeff (n + 1) (totalChernSeries c * totalSegreSeries c) := by
        rw [totalChernSeries_def, add_mul, one_mul, map_add, Finset.sum_mul, map_sum,
          segreClass_def]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs with h1 h2
        · rw [Nat.succ_sub_succ_eq_sub, segreClass_def]
        · omega
        · omega
        · rw [mul_zero]
    _ = 0 := h0

/-- Sign identity $s_n(c^\vee) = (-1)^n s_n(c)$ for Segre classes of the dual Chern family. -/
theorem segreClass_dualChern (c : Fin r → R) (n : ℕ) :
    segreClass (dualChern c) n = (-1 : R) ^ n * segreClass c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · rw [eq_neg_of_add_eq_zero_left (segreClass_succ_add_sum (dualChern c) m),
        eq_neg_of_add_eq_zero_left (segreClass_succ_add_sum c m), mul_neg, neg_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [dualChern_apply, ih (m - (k : ℕ)) (Nat.lt_succ_of_le (Nat.sub_le m k))]
        have hexp : m + 1 = ((k : ℕ) + 1) + (m - (k : ℕ)) := by omega
        rw [hexp, pow_add]
        ring
      · rw [mul_zero]

/-- First Segre class $s_1(c) = -c_0$ when $r \ge 1$. -/
theorem segreClass_one [NeZero r] (c : Fin r → R) : segreClass c 1 = -c ⟨0, NeZero.pos r⟩ := by
  rw [eq_neg_of_add_eq_zero_left (segreClass_succ_add_sum c 0), neg_inj,
    Finset.sum_eq_single ⟨0, NeZero.pos r⟩]
  · simp
  · intro k _ hk
    have hk0 : ¬ (k : ℕ) ≤ 0 := fun hle ↦ hk (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [hk0]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Second Segre class $s_2(c) = c_0^2 - c_1$ when $r \ge 2$. -/
theorem segreClass_two (hr : 2 ≤ r) (c : Fin r → R) :
    segreClass c 2 = c ⟨0, by omega⟩ ^ 2 - c ⟨1, by omega⟩ := by
  have : NeZero r := ⟨by omega⟩
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hsum : (∑ k : Fin r, if (k : ℕ) ≤ 1 then c k * segreClass c (1 - (k : ℕ)) else 0) =
      c i0 * segreClass c 1 + c i1 * segreClass c 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1})]
    · rw [Finset.sum_pair hne]; simp [i0, i1]
    · intro k _ hk
      have hk2 : ¬ (k : ℕ) ≤ 1 := by
        intro hle
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact hk.1 (Fin.ext h0)
        · exact hk.2 (Fin.ext h1)
      simp [hk2]
  rw [eq_neg_of_add_eq_zero_left (segreClass_succ_add_sum c 1), hsum, segreClass_one,
    segreClass_zero]
  ring

/-- Fulton's Segre pushforward identity
$\pi_*^\vee(\xi_{c^\vee}^{r - 1 + n}) = s_n(c)$ ($r \ge 1$). -/
theorem relPushforward_dualChern_pow_eq_segreClass [NeZero r] (c : Fin r → R) (n : ℕ) :
    relPushforward (dualChern c) (tautologicalClass (dualChern c) ^ (r - 1 + n)) =
      segreClass c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [Nat.add_zero, relPushforward_tautologicalClass_pow_pred, segreClass_zero]
    · have hrpos : 1 ≤ r := NeZero.pos r
      have hexp : r - 1 + (m + 1) = r + m := by omega
      have hrel := congr_arg (fun z ↦ z * tautologicalClass (dualChern c) ^ m)
        (grothendieck_relation (dualChern c))
      simp only [add_mul, Finset.sum_mul, mul_assoc, zero_mul, ← pow_add] at hrel
      have hpush := congr_arg (relPushforward (dualChern c)) hrel
      rw [map_add, map_sum, map_zero] at hpush
      have hsum : (∑ k : Fin r,
          relPushforward (dualChern c)
            (AdjoinRoot.of (grothendieckChernPoly (dualChern c))
              ((-1 : R) ^ ((k : ℕ) + 1) * dualChern c k) *
              tautologicalClass (dualChern c) ^ (r - 1 - (k : ℕ) + m))) =
          ∑ k : Fin r, (if (k : ℕ) ≤ m then c k * segreClass c (m - (k : ℕ)) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hck : (-1 : R) ^ ((k : ℕ) + 1) * dualChern c k = c k := by
          simpa only [dualChern_apply] using congr_fun (dualChern_dualChern c) k
        rw [hck, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]
        split_ifs with hk
        · have hklt : (k : ℕ) < r := k.isLt
          have hpow : r - 1 - (k : ℕ) + m = r - 1 + (m - (k : ℕ)) := by omega
          rw [hpow, ih (m - (k : ℕ)) (Nat.lt_succ_of_le (Nat.sub_le m k))]
        · have hklt : (k : ℕ) < r := k.isLt
          have hlt : r - 1 - (k : ℕ) + m < r - 1 := by omega
          rw [relPushforward_tautologicalClass_pow_of_lt _ hlt, mul_zero]
      rw [hsum] at hpush
      rw [hexp, eq_neg_of_add_eq_zero_left hpush,
        eq_neg_of_add_eq_zero_left (segreClass_succ_add_sum c m)]

/-- Pushforward of tautological powers $\pi_*(\xi_c^{r - 1 + n}) = s_n(c^\vee)$ ($r \ge 1$). -/
theorem relPushforward_pow_eq_segreClass_dualChern [NeZero r] (c : Fin r → R) (n : ℕ) :
    relPushforward c (tautologicalClass c ^ (r - 1 + n)) = segreClass (dualChern c) n := by
  have h := relPushforward_dualChern_pow_eq_segreClass (dualChern c) n
  rwa [dualChern_dualChern] at h

/-- Pushforward of tautological powers $\pi_*(\xi_c^{r - 1 + n}) = (-1)^n s_n(c)$ ($r \ge 1$). -/
theorem relPushforward_pow_eq_signed_segreClass [NeZero r] (c : Fin r → R) (n : ℕ) :
    relPushforward c (tautologicalClass c ^ (r - 1 + n)) = (-1 : R) ^ n * segreClass c n := by
  rw [relPushforward_pow_eq_segreClass_dualChern, segreClass_dualChern]

/-- Chern class family $c \otimes l$ of a rank-$r$ bundle twisted by a line bundle of first Chern
class $l \in R$. -/
def twistChern (c : Fin r → R) (l : R) : Fin r → R :=
  fun k ↦ (r.choose ((k : ℕ) + 1) : R) * l ^ ((k : ℕ) + 1) +
    ∑ j : Fin r, if (j : ℕ) ≤ (k : ℕ) then
      ((r - 1 - (j : ℕ)).choose ((k : ℕ) - (j : ℕ)) : R) * c j * l ^ ((k : ℕ) - (j : ℕ)) else 0

/-- Unfolding lemma for the twisted Chern class family `twistChern c l`. -/
lemma twistChern_def (c : Fin r → R) (l : R) :
    twistChern c l =
      fun k : Fin r ↦ (r.choose ((k : ℕ) + 1) : R) * l ^ ((k : ℕ) + 1) +
        ∑ j : Fin r, if (j : ℕ) ≤ (k : ℕ) then
          ((r - 1 - (j : ℕ)).choose ((k : ℕ) - (j : ℕ)) : R) * c j * l ^ ((k : ℕ) - (j : ℕ))
        else 0 := by rfl

/-- Coordinatewise evaluation of `twistChern`. -/
@[grind =] lemma twistChern_apply (c : Fin r → R) (l : R) (k : Fin r) :
    twistChern c l k = (r.choose ((k : ℕ) + 1) : R) * l ^ ((k : ℕ) + 1) +
      ∑ j : Fin r, if (j : ℕ) ≤ (k : ℕ) then
        ((r - 1 - (j : ℕ)).choose ((k : ℕ) - (j : ℕ)) : R) * c j * l ^ ((k : ℕ) - (j : ℕ))
      else 0 := by rfl

/-- Polynomial translation identity $P_{c \otimes l}(X) = P_c(X - l)$ in $R[X]$. -/
theorem grothendieckChernPoly_twistChern (c : Fin r → R) (l : R) :
    grothendieckChernPoly (twistChern c l) = (grothendieckChernPoly c).comp (X - C l) := by
  have hsub : X - C l = X + C (-l) := by rw [sub_eq_add_neg, map_neg]
  have hsum_zero : ∀ {m : ℕ} (hm : r ≤ m),
      ∑ k : Fin r, ((C ((-1 : R) ^ ((k : ℕ) + 1) * c k) *
        X ^ (r - 1 - (k : ℕ))).comp (X + C (-l))).coeff m = 0 := fun hm ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
  ext n
  rcases lt_trichotomy n r with hlt | rfl | hgt
  · rw [coeff_grothendieckChernPoly_lt (twistChern c l) hlt]
    let k : Fin r := (⟨n, hlt⟩ : Fin r).rev
    have hk : (k : ℕ) = r - (n + 1) := Fin.val_rev _
    rw [grothendieckChernPoly_def, add_comp, X_pow_comp, sum_comp, coeff_add, finsetSum_coeff,
      hsub, coeff_X_add_C_pow, twistChern_apply, mul_add, Finset.mul_sum]
    congr 1
    · rw [← Nat.choose_symm (le_of_lt hlt)]
      have h1 : r - n = (k : ℕ) + 1 := by omega
      rw [h1, neg_eq_neg_one_mul, mul_pow]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow]
      split_ifs with hjk
      · rw [← Nat.choose_symm (by omega : n ≤ r - 1 - (j : ℕ))]
        have h1 : r - 1 - (j : ℕ) - n = (k : ℕ) - (j : ℕ) := by omega
        have h2 : r - n = ((j : ℕ) + 1) + ((k : ℕ) - (j : ℕ)) := by omega
        rw [h1, h2, neg_eq_neg_one_mul, mul_pow, pow_add]
        ring
      · rw [mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
  · rw [coeff_grothendieckChernPoly_self, grothendieckChernPoly_def, add_comp, X_pow_comp,
      sum_comp, coeff_add, finsetSum_coeff, hsub, coeff_X_add_C_pow, Nat.sub_self, pow_zero,
      one_mul, Nat.choose_self, Nat.cast_one, hsum_zero le_rfl, add_zero]
  · rw [coeff_grothendieckChernPoly_of_gt _ hgt, grothendieckChernPoly_def, add_comp, X_pow_comp,
      sum_comp, coeff_add, finsetSum_coeff, hsub, coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_add, hsum_zero (le_of_lt hgt)]

/-- Untwisted identity $c \otimes 0 = c$ for line-bundle Chern twists. -/
@[simp, grind =] theorem twistChern_zero (c : Fin r → R) : twistChern c 0 = c := by
  apply grothendieckChernPoly_injective
  rw [grothendieckChernPoly_twistChern, map_zero, sub_zero, comp_X]

/-- Associativity $(c \otimes l_1) \otimes l_2 = c \otimes (l_1 + l_2)$ of iterated line-bundle
Chern twists. -/
theorem twistChern_twistChern (c : Fin r → R) (l₁ l₂ : R) :
    twistChern (twistChern c l₁) l₂ = twistChern c (l₁ + l₂) := by
  apply grothendieckChernPoly_injective
  rw [grothendieckChernPoly_twistChern, grothendieckChernPoly_twistChern,
    grothendieckChernPoly_twistChern, comp_assoc]
  congr 1
  rw [sub_comp, X_comp, C_comp, map_add, sub_sub, add_comm]

private lemma eval₂_grothendieckChernPoly_twistChern {A : Type*} [CommRing A] (f : R →+* A)
    (c : Fin r → R) (l : R) (x : A) :
    eval₂ f x (grothendieckChernPoly (twistChern c l)) =
      eval₂ f (x - f l) (grothendieckChernPoly c) := by
  rw [grothendieckChernPoly_twistChern, eval₂_comp, eval₂_sub, eval₂_X, eval₂_C]

/-- Canonical $R$-algebra isomorphism
$\mathrm{AdjoinRoot}(P_{c \otimes l}) \simeq_{\mathrm{Alg}} \mathrm{AdjoinRoot}(P_c)$ sending
$\xi_{c \otimes l} \mapsto \xi_c + l$. -/
noncomputable def twistGrothendieckAlgEquiv (c : Fin r → R) (l : R) :
    AdjoinRoot (grothendieckChernPoly (twistChern c l)) ≃ₐ[R]
      AdjoinRoot (grothendieckChernPoly c) :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (grothendieckChernPoly (twistChern c l))
      (Algebra.ofId R _) (tautologicalClass c + algebraMap R _ l) (by
        have hf : (↑(Algebra.ofId R (AdjoinRoot (grothendieckChernPoly c))) : R →+* _) =
            AdjoinRoot.of (grothendieckChernPoly c) := rfl
        rw [eval₂_grothendieckChernPoly_twistChern, hf, AdjoinRoot.algebraMap_eq,
          add_sub_cancel_right, tautologicalClass_def, AdjoinRoot.eval₂_root]))
    (AdjoinRoot.liftAlgHom (grothendieckChernPoly c)
      (Algebra.ofId R _) (tautologicalClass (twistChern c l) - algebraMap R _ l) (by
        have hf :
            (↑(Algebra.ofId R (AdjoinRoot (grothendieckChernPoly (twistChern c l)))) : R →+* _) =
              AdjoinRoot.of (grothendieckChernPoly (twistChern c l)) := rfl
        have h := eval₂_grothendieckChernPoly_twistChern
          (AdjoinRoot.of (grothendieckChernPoly (twistChern c l))) c l
          (tautologicalClass (twistChern c l))
        rw [tautologicalClass_def, AdjoinRoot.eval₂_root] at h
        rw [hf, tautologicalClass_def, AdjoinRoot.algebraMap_eq, ← h]))
    (by apply AdjoinRoot.algHom_ext; simp [tautologicalClass_def])
    (by apply AdjoinRoot.algHom_ext; simp [tautologicalClass_def])

/-- Forward action of `twistGrothendieckAlgEquiv` on the tautological class $\xi_{c \otimes l}$. -/
@[simp, grind =] lemma twistGrothendieckAlgEquiv_tautologicalClass (c : Fin r → R) (l : R) :
    twistGrothendieckAlgEquiv c l (tautologicalClass (twistChern c l)) =
      tautologicalClass c + algebraMap R _ l := by
  simp [twistGrothendieckAlgEquiv, tautologicalClass_def]

/-- Inverse action of `twistGrothendieckAlgEquiv` on the tautological class $\xi_c$. -/
@[simp, grind =] lemma twistGrothendieckAlgEquiv_symm_tautologicalClass (c : Fin r → R) (l : R) :
    (twistGrothendieckAlgEquiv c l).symm (tautologicalClass c) =
      tautologicalClass (twistChern c l) - algebraMap R _ l := by
  simp [twistGrothendieckAlgEquiv, tautologicalClass_def]

/-- Line-bundle twist invariance $\pi_*(\Phi_{c, l}(z)) = \pi_*'(z)$ of the relative pushforward
trace ($r \ge 1$). -/
@[simp, grind =] theorem relPushforward_twistGrothendieckAlgEquiv [NeZero r] (c : Fin r → R)
    (l : R) (z : AdjoinRoot (grothendieckChernPoly (twistChern c l))) :
    relPushforward c (twistGrothendieckAlgEquiv c l z) =
      relPushforward (twistChern c l) z := by
  have hlin : (relPushforward c).comp (twistGrothendieckAlgEquiv c l).toLinearMap =
      relPushforward (twistChern c l) := by
    apply (grothendieckBasis (twistChern c l)).ext
    intro i
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, grothendieckBasis_apply, map_pow,
      twistGrothendieckAlgEquiv_tautologicalClass]
    rw [add_pow, map_sum]
    have hvan : ∀ m < r - 1, ∀ k : ℕ, relPushforward c
        (tautologicalClass c ^ m * (algebraMap R _ l) ^ (k - m) * (k.choose m : _)) = 0 := by
      intro m hmlt k
      rw [← map_pow, mul_assoc, ← map_natCast (algebraMap R _), ← map_mul,
        mul_comm (tautologicalClass c ^ m), ← Algebra.smul_def, map_smul,
        relPushforward_tautologicalClass_pow_of_lt _ hmlt, smul_zero]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.isLt) with hlt | heq
    · rw [relPushforward_tautologicalClass_pow_of_lt _ hlt]
      exact Finset.sum_eq_zero fun m hm ↦
        hvan m (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hm) hlt) i
    · rw [heq, relPushforward_tautologicalClass_pow_pred, Finset.sum_eq_single (r - 1)]
      · simp
      · intro m hm hne
        exact hvan m (lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hm) hne) (r - 1)
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_range_succ_iff.mpr le_rfl))
  exact LinearMap.congr_fun hlin z

/-- Inverse twist invariance $\pi_*'(\Phi_{c, l}^{-1}(z)) = \pi_*(z)$ of the relative pushforward
trace ($r \ge 1$). -/
@[simp, grind =] theorem relPushforward_twistGrothendieckAlgEquiv_symm [NeZero r] (c : Fin r → R)
    (l : R) (z : AdjoinRoot (grothendieckChernPoly c)) :
    relPushforward (twistChern c l) ((twistGrothendieckAlgEquiv c l).symm z) =
      relPushforward c z := by
  have h := relPushforward_twistGrothendieckAlgEquiv c l ((twistGrothendieckAlgEquiv c l).symm z)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

end SegreSeries

section RankTwo

open Polynomial

variable {R : Type*} [CommRing R]

/-- Rank-two Grothendieck Chern polynomial $P_{(c_0, c_1)}(X) = X^2 - c_0 X + c_1$. -/
theorem grothendieckChernPoly_fin_two (c : Fin 2 → R) :
    grothendieckChernPoly c = X ^ 2 - C (c 0) * X + C (c 1) := by
  ext n
  rcases n with _ | _ | m
  · simpa [Fin.rev] using coeff_grothendieckChernPoly_lt c (by decide : 0 < 2)
  · simpa [Fin.rev, sub_eq_add_neg] using coeff_grothendieckChernPoly_lt c (by decide : 1 < 2)
  · rw [grothendieckChernPoly_def, Fin.sum_univ_two]
    simp [coeff_X_pow, sub_eq_add_neg]

/-- Rank-two Grothendieck quadratic relation $\xi_c^2 = c_0 \xi_c - c_1$. -/
theorem tautologicalClass_sq_fin_two (c : Fin 2 → R) :
    tautologicalClass c ^ 2 = AdjoinRoot.of (grothendieckChernPoly c) (c 0) * tautologicalClass c -
      AdjoinRoot.of (grothendieckChernPoly c) (c 1) := by
  have hmk : AdjoinRoot.mk (grothendieckChernPoly c) (grothendieckChernPoly c) = 0 :=
    AdjoinRoot.mk_self
  conv at hmk => lhs; arg 2; rw [grothendieckChernPoly_fin_two]
  simp only [map_add, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← tautologicalClass_def] at hmk
  rw [← sub_eq_zero]
  convert hmk using 1
  ring

/-- Rank-two relative pushforward $\pi_*(1) = 0$. -/
@[simp, grind =] theorem relPushforward_one_fin_two (c : Fin 2 → R) : relPushforward c 1 = 0 := by
  simpa using relPushforward_tautologicalClass_pow_of_lt c (i := 0) Nat.zero_lt_one

/-- Rank-two relative pushforward $\pi_*(\xi_c) = 1$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_fin_two (c : Fin 2 → R) :
    relPushforward c (tautologicalClass c) = 1 := by
  simpa using relPushforward_tautologicalClass_pow_pred c

/-- Rank-two relative pushforward $\pi_*(\xi_c^2) = c_0$. -/
theorem relPushforward_tautologicalClass_sq_fin_two (c : Fin 2 → R) :
    relPushforward c (tautologicalClass c ^ 2) = c 0 := by
  have h := relPushforward_pow_eq_signed_segreClass c 1
  rw [Nat.add_sub_cancel' (by decide : 1 ≤ 2), pow_one, segreClass_one] at h
  simpa using h

/-- Rank-two relative pushforward $\pi_*(\xi_c^3) = c_0^2 - c_1$. -/
theorem relPushforward_tautologicalClass_cube_fin_two (c : Fin 2 → R) :
    relPushforward c (tautologicalClass c ^ 3) = c 0 ^ 2 - c 1 := by
  have h := relPushforward_pow_eq_signed_segreClass c 2
  have h2 : 2 - 1 + 2 = 3 := rfl
  rw [h2, neg_one_sq, one_mul, segreClass_two le_rfl] at h
  exact h

/-- First twisted Chern class $(c \otimes l)_0 = c_0 + 2l$ in rank two. -/
theorem twistChern_fin_two_zero (c : Fin 2 → R) (l : R) :
    twistChern c l 0 = c 0 + 2 * l := by
  rw [twistChern_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, le_rfl, ↓reduceIte,
    Nat.not_le_of_gt Nat.zero_lt_one, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Second twisted Chern class $(c \otimes l)_1 = c_1 + c_0 l + l^2$ in rank two. -/
theorem twistChern_fin_two_one (c : Fin 2 → R) (l : R) :
    twistChern c l 1 = c 1 + c 0 * l + l ^ 2 := by
  rw [twistChern_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, Nat.zero_le, le_rfl,
    ↓reduceIte, pow_zero, pow_one, Nat.choose_self, Nat.cast_one]
  ring

end RankTwo

section ChowBridge

open TensorProduct TauCeti.AlgebraicGeometry.Chow

universe u

variable {r : ℕ}

/-- Scheme-grounded Leray–Hirsch $\mathbb{Z}$-linear isomorphism
$\mathrm{CH}_k(X)^r \simeq_{\mathbb{Z}} \mathrm{AdjoinRoot}(P_c) \otimes_{\mathbb{Z}}
\mathrm{CH}_k(X)$ on the dimension-$k$ Chow group `TauCeti.AlgebraicGeometry.Chow.ChowGroup` of any
locally Noetherian scheme $X$ ($k \in \mathbb{Z}$). -/
noncomputable def chowLerayHirschEquiv (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ)
    (c : Fin r → ℤ) :
    (Fin r → ChowGroup X k) ≃ₗ[ℤ] (AdjoinRoot (grothendieckChernPoly c) ⊗[ℤ] ChowGroup X k) :=
  lerayHirschEquiv c (ChowGroup X k)

/-- Unfolding lemma identifying `chowLerayHirschEquiv X k c` with
`lerayHirschEquiv c (ChowGroup X k)`. -/
lemma chowLerayHirschEquiv_def (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ) (c : Fin r → ℤ) :
    chowLerayHirschEquiv X k c = lerayHirschEquiv c (ChowGroup X k) := by rfl

/-- Forward evaluation of `chowLerayHirschEquiv` sending
$(\gamma_0, \dots, \gamma_{r-1}) \mapsto \sum_{i=0}^{r-1} \xi_c^i \otimes \gamma_i$. -/
@[simp, grind =] lemma chowLerayHirschEquiv_apply (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ)
    (c : Fin r → ℤ) (γ : Fin r → ChowGroup X k) :
    chowLerayHirschEquiv X k c γ =
      ∑ i : Fin r, (tautologicalClass c ^ (i : ℕ)) ⊗ₜ[ℤ] γ i :=
  lerayHirschEquiv_apply c γ

/-- Inverse evaluation of `chowLerayHirschEquiv` on pure tensors $z \otimes \gamma$. -/
@[simp, grind =] lemma chowLerayHirschEquiv_symm_tmul (X : Scheme.{u}) [IsLocallyNoetherian X]
    (k : ℤ) (c : Fin r → ℤ) (z : AdjoinRoot (grothendieckChernPoly c)) (γ : ChowGroup X k)
    (i : Fin r) :
    (chowLerayHirschEquiv X k c).symm (z ⊗ₜ[ℤ] γ) i = grothendieckCoordEquiv c z i • γ :=
  lerayHirschEquiv_symm_tmul c z γ i

/-- Over any one-point locally Noetherian scheme $X$, identifying
$\mathrm{CH}_0(X) \simeq \mathbb{Z}$ via `TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique`
yields a canonical $\mathbb{Z}$-linear isomorphism
$\mathrm{CH}_0(X)^r \simeq_{\mathbb{Z}} \mathrm{AdjoinRoot}(P_c)$. -/
noncomputable def chowGrothendieckEquivOfUnique (X : Scheme.{u}) [IsLocallyNoetherian X] [Unique X]
    (c : Fin r → ℤ) :
    (Fin r → ChowGroup X 0) ≃ₗ[ℤ] AdjoinRoot (grothendieckChernPoly c) :=
  (LinearEquiv.piCongrRight fun _ : Fin r ↦
    (ChowGroup.equivIntOfUnique X).toIntLinearEquiv).trans (grothendieckCoordEquiv c).symm

/-- Unfolding lemma for `chowGrothendieckEquivOfUnique X c`. -/
lemma chowGrothendieckEquivOfUnique_def (X : Scheme.{u}) [IsLocallyNoetherian X] [Unique X]
    (c : Fin r → ℤ) :
    chowGrothendieckEquivOfUnique X c =
      (LinearEquiv.piCongrRight fun _ : Fin r ↦
        (ChowGroup.equivIntOfUnique X).toIntLinearEquiv).trans
          (grothendieckCoordEquiv c).symm := by rfl

/-- Forward evaluation of `chowGrothendieckEquivOfUnique` expanding
$(\gamma_0, \dots, \gamma_{r-1})$ in the tautological basis via zero-cycle evaluation on $X$. -/
@[simp, grind =] lemma chowGrothendieckEquivOfUnique_apply (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Unique X] (c : Fin r → ℤ) (γ : Fin r → ChowGroup X 0) :
    chowGrothendieckEquivOfUnique X c γ =
      ∑ i : Fin r, ChowGroup.equivIntOfUnique X (γ i) • tautologicalClass c ^ (i : ℕ) := by
  rw [chowGrothendieckEquivOfUnique_def]
  simp

/-- Inverse evaluation of `chowGrothendieckEquivOfUnique` extracting the $i$-th Leray–Hirsch
remainder coefficient in $\mathrm{CH}_0(X)$. -/
@[simp, grind =] lemma chowGrothendieckEquivOfUnique_symm_apply (X : Scheme.{u})
    [IsLocallyNoetherian X] [Unique X] (c : Fin r → ℤ) (z : AdjoinRoot (grothendieckChernPoly c))
    (i : Fin r) :
    (chowGrothendieckEquivOfUnique X c).symm z i =
      (ChowGroup.equivIntOfUnique X).symm (grothendieckCoordEquiv c z i) := by
  rw [chowGrothendieckEquivOfUnique_def]
  simp

/-- Over $X = \mathrm{Spec}(K)$ for a field $K$, `chowGrothendieckEquivOfUnique` specializes to a
canonical $\mathbb{Z}$-linear isomorphism
$\mathrm{CH}_0(\mathrm{Spec}(K))^r \simeq_{\mathbb{Z}} \mathrm{AdjoinRoot}(P_c)$. -/
noncomputable def specFieldChowGrothendieckEquiv (K : Type u) [Field K] (c : Fin r → ℤ) :
    (Fin r → ChowGroup (Spec (.of K)) 0) ≃ₗ[ℤ] AdjoinRoot (grothendieckChernPoly c) :=
  chowGrothendieckEquivOfUnique (Spec (.of K)) c

/-- Unfolding lemma identifying `specFieldChowGrothendieckEquiv K c` with
`chowGrothendieckEquivOfUnique (Spec (.of K)) c`. -/
lemma specFieldChowGrothendieckEquiv_def (K : Type u) [Field K] (c : Fin r → ℤ) :
    specFieldChowGrothendieckEquiv K c = chowGrothendieckEquivOfUnique (Spec (.of K)) c := by rfl

/-- Forward evaluation of `specFieldChowGrothendieckEquiv` in the tautological basis on
$\mathrm{Spec}(K)$. -/
@[simp, grind =] lemma specFieldChowGrothendieckEquiv_apply (K : Type u) [Field K] (c : Fin r → ℤ)
    (γ : Fin r → ChowGroup (Spec (.of K)) 0) :
    specFieldChowGrothendieckEquiv K c γ =
      ∑ i : Fin r,
        ChowGroup.equivIntOfUnique (Spec (.of K)) (γ i) • tautologicalClass c ^ (i : ℕ) :=
  chowGrothendieckEquivOfUnique_apply (Spec (.of K)) c γ

/-- Inverse evaluation of `specFieldChowGrothendieckEquiv` extracting the $i$-th Leray–Hirsch
remainder coefficient in $\mathrm{CH}_0(\mathrm{Spec}(K))$. -/
@[simp, grind =] lemma specFieldChowGrothendieckEquiv_symm_apply (K : Type u) [Field K]
    (c : Fin r → ℤ) (z : AdjoinRoot (grothendieckChernPoly c)) (i : Fin r) :
    (specFieldChowGrothendieckEquiv K c).symm z i =
      (ChowGroup.equivIntOfUnique (Spec (.of K))).symm (grothendieckCoordEquiv c z i) :=
  chowGrothendieckEquivOfUnique_symm_apply (Spec (.of K)) c z i

/-- Non-vacuity witness: for any one-point locally Noetherian scheme $X$ (such as
$\mathrm{Spec}(K)$ over a field $K$) and any $r \ge 1$, the Chow module $\mathrm{CH}_0(X)^r$ is
nontrivial. -/
theorem nontrivial_pi_chowGroup_zero_of_unique (X : Scheme.{u}) [IsLocallyNoetherian X] [Unique X]
    [NeZero r] : Nontrivial (Fin r → ChowGroup X 0) :=
  (chowGrothendieckEquivOfUnique X (0 : Fin r → ℤ)).toEquiv.nontrivial

end ChowBridge

end AlgebraicGeometry.ProjectiveBundle
