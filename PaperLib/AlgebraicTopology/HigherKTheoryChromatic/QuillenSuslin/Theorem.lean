module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.HorrocksLinear
import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.HorrocksTheorem
import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MonicLocalization
import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenPatching.LocalPatching
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.Integer

/-!
# The Quillen–Suslin Theorem (Serre's Problem)

Complete proof under standard Lean axioms of the **Quillen–Suslin theorem** (Quillen 1976; Suslin
1976): every
finitely generated projective module over `MvPolynomial σ R` (with `R` a PID and `σ` finite) is
free, assembled from the PID monic localization theorem (`MonicLocalization`), the matrix Quillen
patching theorem (`QuillenPatching`), and the affine Horrocks theorem (`HorrocksLinear`,
`HorrocksTheorem`), together with direct base cases (`n = 0` over PIDs, `n = 1` over fields) and
algebraic corollaries (Serre's problem over fields, over `ℤ`, univariate PIDs, finite-rank
freeness, stably free cancellation, and Suslin's unimodular row completion).

## Main declarations

- `MvPolynomial.free_of_projective_of_isPrincipalIdealRing`,
  `MvPolynomial.free_of_projective_mvPolynomial_isEmpty`,
  `MvPolynomial.free_of_projective_mvPolynomial_fin_zero`,
  `MvPolynomial.free_of_projective_polynomial_field`,
  `MvPolynomial.free_of_projective_mvPolynomial_fin_one_field`: base cases in Lean with standard
  axioms.
- `MvPolynomial.quillen_suslin`: the Quillen–Suslin theorem (Quillen 1976; Suslin 1976).
- `MvPolynomial.free_of_projective_mvPolynomial_field`,
  `MvPolynomial.free_of_projective_mvPolynomial_int`,
  `MvPolynomial.free_of_projective_polynomial_pid`,
  `MvPolynomial.exists_linearEquiv_fin_of_projective_mvPolynomial`,
  `MvPolynomial.stably_free_mvPolynomial_rank_and_equiv`,
  `MvPolynomial.free_of_stably_free_mvPolynomial`,
  `MvPolynomial.exists_gl_first_row_eq_of_unimodular`: consequences of Quillen–Suslin.
-/

public section

noncomputable section

universe u v w

/-! ### Private Algebraic Helpers (under standard Lean axioms) -/

section PrivateHelpers

private theorem moduleFinite_compHom_of_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) {M : Type*} [AddCommGroup M] [Module B M] [Module.Finite B M] :
    @Module.Finite A M _ _ (Module.compHom M e.toRingHom) := by
  let _ : Module A M := Module.compHom M e.toRingHom
  obtain ⟨s, hs⟩ := ‹Module.Finite B M›
  refine ⟨⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
  have hm : m ∈ Submodule.span B (s : Set M) := by rw [hs]; trivial
  refine Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun b x _ hx ↦ ?_) hm
  have hsmul : b • x = (e.symm b) • x := by
    change b • x = e (e.symm b) • x; rw [e.apply_symm_apply]
  rw [hsmul]; exact Submodule.smul_mem _ (e.symm b) hx

private theorem moduleProjective_compHom_of_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) {M : Type*} [AddCommGroup M] [Module B M] [Module.Projective B M] :
    @Module.Projective A _ M _ (Module.compHom M e.toRingHom) := by
  let _ : Module A M := Module.compHom M e.toRingHom
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Finsupp.linearCombination B id)
    LinearMap.id (Finsupp.linearCombination_id_surjective B M)
  let sA : M →ₗ[A] (M →₀ A) :=
    { toFun m := (s m).mapRange e.symm (map_zero e.symm)
      map_add' x y := by ext m; simp [map_add]
      map_smul' a x := by
        ext m; change e.symm ((s (e a • x)) m) = a * e.symm ((s x) m)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply] }
  refine Module.Projective.of_split sA (Finsupp.linearCombination A id) ?_
  apply LinearMap.ext; intro m
  have hsm : Finsupp.linearCombination B id (s m) = m := LinearMap.congr_fun hs m
  change Finsupp.linearCombination A id ((s m).mapRange e.symm (map_zero e.symm)) = m
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro; exact zero_smul A _)]
  calc (s m).sum (fun x b ↦ (e.symm b) • x)
      = (s m).sum (fun x b ↦ b • x) := Finsupp.sum_congr fun x _ ↦ by
        change e (e.symm (s m x)) • x = (s m x) • x; rw [e.apply_symm_apply]
    _ = m := hsm

private theorem moduleFree_of_compHom_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) {M : Type*} [AddCommGroup M] [Module B M]
    (hfree : @Module.Free A M _ _ (Module.compHom M e.toRingHom)) :
    Module.Free B M := by
  let _ : Module A M := Module.compHom M e.toRingHom
  let b := @Module.Free.chooseBasis A M _ _ (Module.compHom M e.toRingHom) hfree
  let ι := @Module.Free.ChooseBasisIndex A M _ _ (Module.compHom M e.toRingHom) hfree
  let eB : M ≃ₗ[B] (ι →₀ B) :=
    { toFun m := (b.repr m).mapRange e (map_zero e)
      invFun f := b.repr.symm (f.mapRange e.symm (map_zero e.symm))
      left_inv m := by
        dsimp only
        have h : ((b.repr m).mapRange e (map_zero e)).mapRange e.symm (map_zero e.symm) =
            b.repr m := by ext i; simp
        rw [h, b.repr.symm_apply_apply]
      right_inv f := by
        dsimp only
        have h : (f.mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e) = f := by
          ext i; simp
        rw [b.repr.apply_symm_apply, h]
      map_add' x y := by ext i; simp [map_add]
      map_smul' r x := by
        ext i
        have hsmul : r • x = (e.symm r) • x := by
          change r • x = e (e.symm r) • x; rw [e.apply_symm_apply]
        rw [hsmul]
        change e ((b.repr ((e.symm r) • x)) i) = r * e ((b.repr x) i)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, e.apply_symm_apply] }
  exact Module.Free.of_equiv eB.symm

private theorem matrix_map_mul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {l m n : ℕ} (M : Matrix (Fin l) (Fin m) A) (N : Matrix (Fin m) (Fin n) A) :
    (M * N).map f = M.map f * N.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private theorem matrix_map_one {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) A).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem matrix_map_smul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {m n : ℕ} (a : A) (M : Matrix (Fin m) (Fin n) A) :
    (a • M).map f = f a • M.map f := by
  ext i j; simp

private theorem toMatrix'_mulVecLin_eq {A : Type*} [CommRing A] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) A) : LinearMap.toMatrix' M.mulVecLin = M := by
  refine Matrix.ext fun i j ↦ ?_
  rw [LinearMap.toMatrix'_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single]; simp [Matrix.col]

private theorem exists_idempotent_equiv_of_projective {A : Type u} [CommRing A]
    {M : Type w} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    ∃ (m : ℕ) (E : Matrix (Fin m) (Fin m) A),
      E * E = E ∧ Nonempty (M ≃ₗ[A] LinearMap.range E.mulVecLin) := by
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let φ : (Fin m → A) →ₗ[A] M :=
    { toFun v := ∑ i : Fin m, v i • g i
      map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' a v := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_smul a (v i) (g i) }
  have hφ_surj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range g) := by rw [hg]; trivial
    refine Submodule.span_induction ?_ ⟨0, by simp [φ]⟩ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [φ, Pi.single_apply]
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add φ u v⟩
    · rintro a _ _ ⟨u, rfl⟩
      exact ⟨a • u, map_smul φ a u⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
  have hφs : ∀ x : M, φ (s x) = x := fun x ↦ LinearMap.congr_fun hs x
  let p : (Fin m → A) →ₗ[A] (Fin m → A) := s.comp φ
  have hpp : p.comp p = p := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, p, hφs]
  let E : Matrix (Fin m) (Fin m) A := LinearMap.toMatrix' p
  have hE : E * E = E := by rw [← LinearMap.toMatrix'_comp, hpp]
  have hEq : E.mulVecLin = p := LinearMap.ext fun v ↦ LinearMap.toMatrix'_mulVec p v
  let e : M ≃ₗ[A] LinearMap.range E.mulVecLin :=
    { toFun x := ⟨s x, ⟨s x, by rw [hEq]; simp [p, hφs]⟩⟩
      invFun y := φ y.1
      left_inv x := hφs x
      right_inv := by
        rintro ⟨y, v, hv⟩
        apply Subtype.ext
        have hpv : p v = y := by simpa [hEq] using hv
        change p y = y
        rw [← hpv]
        exact LinearMap.congr_fun hpp v
      map_add' x y := by apply Subtype.ext; exact map_add s x y
      map_smul' a x := by apply Subtype.ext; exact map_smul s a x }
  exact ⟨m, E, hE, ⟨e⟩⟩

private theorem exists_idempotent_factor_of_free {A : Type u} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) A) (hE : E * E = E)
    (hfree : Module.Free A (LinearMap.range E.mulVecLin)) :
    ∃ (r : ℕ) (U : Matrix (Fin m) (Fin r) A) (V : Matrix (Fin r) (Fin m) A),
      U * V = E ∧ V * U = 1 := by
  let P := LinearMap.range E.mulVecLin
  let inclP : P →ₗ[A] (Fin m → A) := Submodule.subtype P
  let projP : (Fin m → A) →ₗ[A] P := E.mulVecLin.rangeRestrict
  have hproj_incl : projP.comp inclP = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, v, rfl⟩; apply Subtype.ext
    change E.mulVec (E.mulVec v) = E.mulVec v
    rw [Matrix.mulVec_mulVec, hE]
  have _ : Module.Finite A P :=
    Module.Finite.of_surjective projP (Function.LeftInverse.surjective fun x ↦
      LinearMap.congr_fun hproj_incl x)
  let b := Module.Free.chooseBasis A P
  let ι := Module.Free.ChooseBasisIndex A P
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype A P
  let eP : (Fin (Fintype.card ι) → A) ≃ₗ[A] P :=
    (b.equivFun.trans (LinearEquiv.funCongrLeft A A (Fintype.equivFin ι).symm)).symm
  let U : Matrix (Fin m) (Fin (Fintype.card ι)) A :=
    LinearMap.toMatrix' (inclP.comp eP.toLinearMap)
  let V : Matrix (Fin (Fintype.card ι)) (Fin m) A :=
    LinearMap.toMatrix' (eP.symm.toLinearMap.comp projP)
  refine ⟨Fintype.card ι, U, V, ?_, ?_⟩
  · have hcomp :
        (inclP.comp eP.toLinearMap).comp (eP.symm.toLinearMap.comp projP) = E.mulVecLin := by
      apply LinearMap.ext; intro v
      change (eP (eP.symm (projP v))).1 = E.mulVec v
      rw [eP.apply_symm_apply]; rfl
    rw [← LinearMap.toMatrix'_comp, hcomp, toMatrix'_mulVecLin_eq]
  · have hcomp :
        (eP.symm.toLinearMap.comp projP).comp (inclP.comp eP.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro u
      change eP.symm (projP (inclP (eP u))) = u
      rw [show projP (inclP (eP u)) = eP u from LinearMap.congr_fun hproj_incl _,
        eP.symm_apply_apply]
    rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]

private theorem free_of_idempotent_factor {A : Type u} [CommRing A] {m r : ℕ}
    (E : Matrix (Fin m) (Fin m) A)
    (U : Matrix (Fin m) (Fin r) A) (V : Matrix (Fin r) (Fin m) A)
    (hUV : U * V = E) (hVU : V * U = 1) :
    Module.Free A (LinearMap.range E.mulVecLin) := by
  have hEU : E * U = U := by rw [← hUV, Matrix.mul_assoc, hVU, Matrix.mul_one]
  let P := LinearMap.range E.mulVecLin
  let e : (Fin r → A) ≃ₗ[A] P :=
    { toFun u := ⟨U.mulVec u, ⟨U.mulVec u, by
        change E.mulVec (U.mulVec u) = U.mulVec u
        rw [Matrix.mulVec_mulVec, hEU]⟩⟩
      invFun x := V.mulVec x.1
      left_inv u := by
        change V.mulVec (U.mulVec u) = u
        rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
      right_inv := by
        rintro ⟨x, v, hv⟩
        apply Subtype.ext
        change U.mulVec (V.mulVec x) = x
        have hE : E * E = E := by
          calc E * E = (U * V) * (U * V) := by rw [hUV]
            _ = U * (V * U) * V := by simp only [Matrix.mul_assoc]
            _ = U * V := by rw [hVU, Matrix.mul_one]
            _ = E := hUV
        rw [Matrix.mulVec_mulVec, hUV, ← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE]
      map_add' u v := by apply Subtype.ext; exact Matrix.mulVec_add U u v
      map_smul' a u := by apply Subtype.ext; exact Matrix.mulVec_smul U a u }
  exact Module.Free.of_equiv e

private def polyMvSwapTo (R : Type u) [CommRing R] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin n) (Polynomial R) :=
  Polynomial.eval₂RingHom (MvPolynomial.map (Polynomial.C : R →+* Polynomial R))
    (MvPolynomial.C Polynomial.X)

private def polyMvSwapInv (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) (Polynomial R) →+* Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.eval₂Hom
    (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
    (fun i ↦ Polynomial.C (MvPolynomial.X i))

private theorem polyMvSwapTo_map_C {R : Type u} [CommRing R] (n : ℕ) (p : Polynomial R) :
    polyMvSwapTo R n (Polynomial.map MvPolynomial.C p) = MvPolynomial.C p := by
  have h :
      (polyMvSwapTo R n).comp
        (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) =
      MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro r; simp [polyMvSwapTo]
    · simp [polyMvSwapTo]
  exact RingHom.congr_fun h p

private def polyMvSwapEquiv (R : Type u) [CommRing R] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) R) ≃+* MvPolynomial (Fin n) (Polynomial R) :=
  { toFun := polyMvSwapTo R n
    invFun := polyMvSwapInv R n
    left_inv := fun p ↦ RingHom.congr_fun
      (show (polyMvSwapInv R n).comp (polyMvSwapTo R n) =
          RingHom.id (Polynomial (MvPolynomial (Fin n) R)) from by
        have hcomp_C :
            (polyMvSwapInv R n).comp (MvPolynomial.map (Polynomial.C : R →+* Polynomial R)) =
              Polynomial.C := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [polyMvSwapInv]
          · intro i; simp [polyMvSwapInv]
        apply Polynomial.ringHom_ext
        · intro q
          simpa [polyMvSwapTo] using RingHom.congr_fun hcomp_C q
        · simp [polyMvSwapTo, polyMvSwapInv]) p
    right_inv := fun q ↦ RingHom.congr_fun
      (show (polyMvSwapTo R n).comp (polyMvSwapInv R n) =
          RingHom.id (MvPolynomial (Fin n) (Polynomial R)) from by
        apply MvPolynomial.ringHom_ext
        · intro p
          simpa [polyMvSwapInv] using polyMvSwapTo_map_C n p
        · intro i; simp [polyMvSwapTo, polyMvSwapInv]) q
    map_mul' := map_mul (polyMvSwapTo R n)
    map_add' := map_add (polyMvSwapTo R n) }

private theorem clear_monic_denom_factor {R : Type u} [CommRing R] {n m r : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial (Fin n) R)))
    (U_L : Matrix (Fin m) (Fin r)
      (MvPolynomial (Fin n) (Localization (Polynomial.monicSubmonoid R))))
    (V_L : Matrix (Fin r) (Fin m)
      (MvPolynomial (Fin n) (Localization (Polynomial.monicSubmonoid R))))
    (hUV_L : U_L * V_L = E.map
      ((MvPolynomial.map
        (algebraMap (Polynomial R) (Localization (Polynomial.monicSubmonoid R)))).comp
        (polyMvSwapEquiv R n).toRingHom))
    (hVU_L : V_L * U_L = 1) :
    ∃ (g : Polynomial (MvPolynomial (Fin n) R))
      (U₀ : Matrix (Fin m) (Fin r) (Polynomial (MvPolynomial (Fin n) R)))
      (V₀ : Matrix (Fin r) (Fin m) (Polynomial (MvPolynomial (Fin n) R))),
      g.Monic ∧ U₀ * V₀ = g • E ∧ V₀ * U₀ = g • 1 := by
  classical
  let S := Polynomial.monicSubmonoid R
  let L := Localization S
  let ι_S : Polynomial R →+* L := algebraMap (Polynomial R) L
  let ι_L : MvPolynomial (Fin n) (Polynomial R) →+* MvPolynomial (Fin n) L :=
    MvPolynomial.map ι_S
  let ι_tot : Polynomial (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin n) L :=
    ι_L.comp (polyMvSwapEquiv R n).toRingHom
  let sU : Finset L :=
    (Finset.univ : Finset (Fin m × Fin r)).biUnion fun ij ↦
      (U_L ij.1 ij.2).support.image fun d ↦ (U_L ij.1 ij.2).coeff d
  let sV : Finset L :=
    (Finset.univ : Finset (Fin r × Fin m)).biUnion fun ij ↦
      (V_L ij.1 ij.2).support.image fun d ↦ (V_L ij.1 ij.2).coeff d
  obtain ⟨f, hf_int⟩ := IsLocalization.exist_integer_multiples_of_finset S (sU ∪ sV)
  have hlift : ∀ (q : MvPolynomial (Fin n) L),
      (∀ d ∈ q.support, q.coeff d ∈ sU ∪ sV) →
      ∃ q' : MvPolynomial (Fin n) (Polynomial R), ι_L q' = MvPolynomial.C (ι_S f.1) * q := by
    intro q hq
    have hcoeff : ∀ d : Fin n →₀ ℕ,
        ∃ c : Polynomial R, ι_S c = ι_S f.1 * q.coeff d := by
      intro d
      by_cases hd : d ∈ q.support
      · obtain ⟨c, hc⟩ := hf_int (q.coeff d) (hq d hd)
        refine ⟨c, ?_⟩
        simpa [ι_S, Algebra.smul_def] using hc
      · refine ⟨0, ?_⟩
        have h0 : q.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
        simp [h0]
    choose c hc using hcoeff
    refine ⟨∑ d ∈ q.support, MvPolynomial.monomial d (c d), ?_⟩
    rw [map_sum]
    calc ∑ d ∈ q.support, ι_L (MvPolynomial.monomial d (c d))
        = ∑ d ∈ q.support, MvPolynomial.monomial d (ι_S f.1 * q.coeff d) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [show ι_L (MvPolynomial.monomial d (c d)) = MvPolynomial.monomial d (ι_S (c d))
              from MvPolynomial.map_monomial ι_S d (c d), hc d]
      _ = ∑ d ∈ q.support, MvPolynomial.C (ι_S f.1) * MvPolynomial.monomial d (q.coeff d) := by
            refine Finset.sum_congr rfl fun d _ ↦ MvPolynomial.C_mul_monomial.symm
      _ = MvPolynomial.C (ι_S f.1) * ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) := by
            rw [← Finset.mul_sum]
      _ = MvPolynomial.C (ι_S f.1) * q := by rw [← q.as_sum]
  have hU_entry : ∀ i j, ∃ p : MvPolynomial (Fin n) (Polynomial R),
      ι_L p = MvPolynomial.C (ι_S f.1) * U_L i j := fun i j ↦
    hlift (U_L i j) fun d hd ↦ Finset.mem_union_left sV <|
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  have hV_entry : ∀ i j, ∃ p : MvPolynomial (Fin n) (Polynomial R),
      ι_L p = MvPolynomial.C (ι_S f.1) * V_L i j := fun i j ↦
    hlift (V_L i j) fun d hd ↦ Finset.mem_union_right sU <|
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  choose U₁ hU₁ using hU_entry
  choose V₁ hV₁ using hV_entry
  let U₀ : Matrix (Fin m) (Fin r) (Polynomial (MvPolynomial (Fin n) R)) :=
    (Matrix.of U₁).map (polyMvSwapEquiv R n).symm.toRingHom
  let V₀ : Matrix (Fin r) (Fin m) (Polynomial (MvPolynomial (Fin n) R)) :=
    (Matrix.of V₁).map (polyMvSwapEquiv R n).symm.toRingHom
  let g : Polynomial (MvPolynomial (Fin n) R) := Polynomial.map MvPolynomial.C (f.1 * f.1)
  have hf_monic : f.1.Monic := Polynomial.mem_monicSubmonoid.mp f.2
  have hg_monic : g.Monic := (hf_monic.mul hf_monic).map MvPolynomial.C
  have hι_S_inj : Function.Injective ι_S :=
    IsLocalization.injective L (Polynomial.monicSubmonoid_le_nonZeroDivisors R)
  have hι_tot_inj : Function.Injective ι_tot :=
    (MvPolynomial.map_injective ι_S hι_S_inj).comp (polyMvSwapEquiv R n).injective
  let c : MvPolynomial (Fin n) L := MvPolynomial.C (ι_S f.1)
  have hU₀_map : U₀.map ι_tot = c • U_L := by
    refine Matrix.ext fun i j ↦ ?_
    change ι_L (polyMvSwapEquiv R n ((polyMvSwapEquiv R n).symm (U₁ i j))) = c * U_L i j
    rw [RingEquiv.apply_symm_apply]
    exact hU₁ i j
  have hV₀_map : V₀.map ι_tot = c • V_L := by
    refine Matrix.ext fun i j ↦ ?_
    change ι_L (polyMvSwapEquiv R n ((polyMvSwapEquiv R n).symm (V₁ i j))) = c * V_L i j
    rw [RingEquiv.apply_symm_apply]
    exact hV₁ i j
  have hg_map : ι_tot g = c * c := by
    change ι_L (polyMvSwapTo R n (Polynomial.map MvPolynomial.C (f.1 * f.1))) =
      MvPolynomial.C (ι_S f.1) * MvPolynomial.C (ι_S f.1)
    rw [polyMvSwapTo_map_C, MvPolynomial.map_C, map_mul, map_mul]
  refine ⟨g, U₀, V₀, hg_monic, ?_, ?_⟩
  · have hmap : (U₀ * V₀).map ι_tot = (g • E).map ι_tot := by
      rw [matrix_map_mul, hU₀_map, hV₀_map, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hUV_L, matrix_map_smul, hg_map]
    exact Matrix.ext fun i j ↦ hι_tot_inj (congrFun (congrFun hmap i) j)
  · have hmap : (V₀ * U₀).map ι_tot = (g • (1 : Matrix (Fin r) (Fin r) _)).map ι_tot := by
      rw [matrix_map_mul, hV₀_map, hU₀_map, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hVU_L, matrix_map_smul, matrix_map_one, hg_map]
    exact Matrix.ext fun i j ↦ hι_tot_inj (congrFun (congrFun hmap i) j)

end PrivateHelpers

/-! ### Base-Case (under standard Lean axioms) Witnesses -/

namespace MvPolynomial

section BaseCases

/-- **Base case (under standard Lean axioms) over any PID**: every finitely generated projective
module over a
principal ideal domain `R` is free. -/
theorem free_of_projective_of_isPrincipalIdealRing {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type w} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.Free R M := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Finsupp.linearCombination R id)
    LinearMap.id (Finsupp.linearCombination_id_surjective R M)
  have hs_inj : Function.Injective s :=
    Function.LeftInverse.injective (g := Finsupp.linearCombination R id) fun m ↦
      LinearMap.congr_fun hs m
  have _ : Module.IsTorsionFree R M := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r m hrm
    have hsm : r • s m = 0 := by rw [← map_smul, hrm, map_zero]
    rcases smul_eq_zero.mp hsm with hr | hsm0
    · exact Or.inl hr
    · exact Or.inr (hs_inj (hsm0.trans (map_zero s).symm))
  exact Module.free_of_finite_type_torsion_free'

/-- **standard Lean axioms `n = 0` base case**: every finitely generated projective module over
`MvPolynomial σ R`, where `R` is a PID and `σ` is empty, is free. -/
theorem free_of_projective_mvPolynomial_isEmpty {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {σ : Type v} [IsEmpty σ] {M : Type w} [AddCommGroup M]
    [Module (MvPolynomial σ R) M] [Module.Finite (MvPolynomial σ R) M]
    [Module.Projective (MvPolynomial σ R) M] :
    Module.Free (MvPolynomial σ R) M := by
  let e : R ≃+* MvPolynomial σ R := (MvPolynomial.isEmptyRingEquiv R σ).symm
  let _ : Module R M := Module.compHom M e.toRingHom
  have _ : Module.Finite R M := moduleFinite_compHom_of_ringEquiv e
  have _ : Module.Projective R M := moduleProjective_compHom_of_ringEquiv e
  have hfree : Module.Free R M := free_of_projective_of_isPrincipalIdealRing
  exact moduleFree_of_compHom_ringEquiv e hfree

/-- **standard Lean axioms `Fin 0` base case**: every finitely generated projective module over
`MvPolynomial (Fin 0) R`, where `R` is a PID, is free. -/
theorem free_of_projective_mvPolynomial_fin_zero {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type w} [AddCommGroup M]
    [Module (MvPolynomial (Fin 0) R) M] [Module.Finite (MvPolynomial (Fin 0) R) M]
    [Module.Projective (MvPolynomial (Fin 0) R) M] :
    Module.Free (MvPolynomial (Fin 0) R) M :=
  free_of_projective_mvPolynomial_isEmpty

/-- **standard Lean axioms `n = 1` univariate base case over a field**: every finitely
generated projective
module over `Polynomial k`, where `k` is a field, is free (since `Polynomial k` is a PID). -/
theorem free_of_projective_polynomial_field {k : Type u} [Field k]
    {M : Type w} [AddCommGroup M] [Module (Polynomial k) M]
    [Module.Finite (Polynomial k) M] [Module.Projective (Polynomial k) M] :
    Module.Free (Polynomial k) M :=
  free_of_projective_of_isPrincipalIdealRing

/-- **standard Lean axioms `n = 1` multivariate base case over a field**: every finitely
generated projective
module over `MvPolynomial (Fin 1) k`, where `k` is a field, is free. -/
theorem free_of_projective_mvPolynomial_fin_one_field {k : Type u} [Field k]
    {M : Type w} [AddCommGroup M] [Module (MvPolynomial (Fin 1) k) M]
    [Module.Finite (MvPolynomial (Fin 1) k) M] [Module.Projective (MvPolynomial (Fin 1) k) M] :
    Module.Free (MvPolynomial (Fin 1) k) M := by
  let e : Polynomial k ≃+* MvPolynomial (Fin 1) k :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv
  let _ : Module (Polynomial k) M := Module.compHom M e.toRingHom
  have _ : Module.Finite (Polynomial k) M := moduleFinite_compHom_of_ringEquiv e
  have _ : Module.Projective (Polynomial k) M := moduleProjective_compHom_of_ringEquiv e
  have hfree : Module.Free (Polynomial k) M := free_of_projective_polynomial_field
  exact moduleFree_of_compHom_ringEquiv e hfree

end BaseCases

/-! ### Quillen–Suslin Theorem and Corollaries -/

section QuillenSuslin

private theorem quillen_suslin_idempotent (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {m : ℕ}
      (E : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R)), E * E = E →
      ∃ (r : ℕ) (U : Matrix (Fin m) (Fin r) (MvPolynomial (Fin n) R))
        (V : Matrix (Fin r) (Fin m) (MvPolynomial (Fin n) R)),
        U * V = E ∧ V * U = 1 := by
  induction n with
  | zero =>
    intro R _ _ _ m E hE
    let A := MvPolynomial (Fin 0) R
    let P := LinearMap.range E.mulVecLin
    let inclP : P →ₗ[A] (Fin m → A) := Submodule.subtype P
    let projP : (Fin m → A) →ₗ[A] P := E.mulVecLin.rangeRestrict
    have hproj_incl : projP.comp inclP = LinearMap.id := by
      apply LinearMap.ext; rintro ⟨x, v, rfl⟩; apply Subtype.ext
      change E.mulVec (E.mulVec v) = E.mulVec v
      rw [Matrix.mulVec_mulVec, hE]
    have _ : Module.Finite A P :=
      Module.Finite.of_surjective projP (Function.LeftInverse.surjective fun x ↦
        LinearMap.congr_fun hproj_incl x)
    have _ : Module.Projective A P := Module.Projective.of_split inclP projP hproj_incl
    have hfree : Module.Free A P := free_of_projective_mvPolynomial_fin_zero
    exact exists_idempotent_factor_of_free E hE hfree
  | succ n ih =>
    intro R _ _ _ m E hE
    let A := MvPolynomial (Fin n) R
    let eSucc : MvPolynomial (Fin (n + 1)) R ≃+* Polynomial A :=
      (MvPolynomial.finSuccEquiv R n).toRingEquiv
    let E₁ : Matrix (Fin m) (Fin m) (Polynomial A) := E.map eSucc.toRingHom
    have hE₁ : E₁ * E₁ = E₁ := by rw [← matrix_map_mul, hE]
    have hE₁_comp : (1 - E₁) * (1 - E₁) = 1 - E₁ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hE₁, sub_self, sub_zero]
    let S := Polynomial.monicSubmonoid R
    let L := Localization S
    have _ : IsDomain L := Polynomial.isDomain_localization_monicSubmonoid R
    have _ : IsPrincipalIdealRing L := Polynomial.isPrincipalIdealRing_localization_monicSubmonoid R
    let ι_tot : Polynomial A →+* MvPolynomial (Fin n) L :=
      (MvPolynomial.map (algebraMap (Polynomial R) L)).comp (polyMvSwapEquiv R n).toRingHom
    have hEL : E₁.map ι_tot * E₁.map ι_tot = E₁.map ι_tot := by rw [← matrix_map_mul, hE₁]
    have hEL_comp : (1 - E₁).map ι_tot * (1 - E₁).map ι_tot = (1 - E₁).map ι_tot := by
      rw [← matrix_map_mul, hE₁_comp]
    obtain ⟨r₁, U_L₁, V_L₁, hUV_L₁, hVU_L₁⟩ := ih (E₁.map ι_tot) hEL
    obtain ⟨r₂, U_L₂, V_L₂, hUV_L₂, hVU_L₂⟩ := ih ((1 - E₁).map ι_tot) hEL_comp
    obtain ⟨g₁, U₁, V₁, hg₁, hUV₁, hVU₁⟩ :=
      clear_monic_denom_factor E₁ U_L₁ V_L₁ hUV_L₁ hVU_L₁
    obtain ⟨g₂, U₂, V₂, hg₂, hUV₂, hVU₂⟩ :=
      clear_monic_denom_factor (1 - E₁) U_L₂ V_L₂ hUV_L₂ hVU_L₂
    have hlocal : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal],
        let φ := Polynomial.mapRingHom (algebraMap A (Localization.AtPrime 𝔪))
        ∃ W : Matrix.GeneralLinearGroup (Fin m) (Polynomial (Localization.AtPrime 𝔪)),
          W.1 * φ.mapMatrix E₁ * (W⁻¹).1 =
            (Matrix.constAtZero (Localization.AtPrime 𝔪)).mapMatrix (φ.mapMatrix E₁) := by
      intro 𝔪 _
      let Aₘ := Localization.AtPrime 𝔪
      let φ : Polynomial A →+* Polynomial Aₘ := Polynomial.mapRingHom (algebraMap A Aₘ)
      let Eₘ : Matrix (Fin m) (Fin m) (Polynomial Aₘ) := φ.mapMatrix E₁
      have hEₘ : Eₘ * Eₘ = Eₘ := by
        change E₁.map φ * E₁.map φ = E₁.map φ
        rw [← matrix_map_mul, hE₁]
      have hEₘ_comp_eq : (1 - E₁).map φ = 1 - Eₘ := by
        ext i j; by_cases h : i = j <;> simp [Eₘ, h]
      have hEₘ_comp : (1 - Eₘ) * (1 - Eₘ) = 1 - Eₘ := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hEₘ, sub_self, sub_zero]
      have hg₁ₘ : (φ g₁).Monic := hg₁.map (algebraMap A Aₘ)
      have hg₂ₘ : (φ g₂).Monic := hg₂.map (algebraMap A Aₘ)
      have hUV₁ₘ : U₁.map φ * V₁.map φ = φ g₁ • Eₘ := by
        rw [← matrix_map_mul, hUV₁, matrix_map_smul]; rfl
      have hVU₁ₘ : V₁.map φ * U₁.map φ = φ g₁ • 1 := by
        rw [← matrix_map_mul, hVU₁, matrix_map_smul, matrix_map_one]
      have hUV₂ₘ : U₂.map φ * V₂.map φ = φ g₂ • (1 - Eₘ) := by
        rw [← matrix_map_mul, hUV₂, matrix_map_smul, hEₘ_comp_eq]
      have hVU₂ₘ : V₂.map φ * U₂.map φ = φ g₂ • 1 := by
        rw [← matrix_map_mul, hVU₂, matrix_map_smul, matrix_map_one]
      obtain ⟨U₁ₘ, V₁ₘ, hU₁V₁, hV₁U₁⟩ :=
        Matrix.exists_idempotent_factor_of_monic_factor Eₘ hEₘ (φ g₁) hg₁ₘ
          (U₁.map φ) (V₁.map φ) hUV₁ₘ hVU₁ₘ
      obtain ⟨U₂ₘ, V₂ₘ, hU₂V₂, hV₂U₂⟩ :=
        Matrix.exists_idempotent_factor_of_monic_factor (1 - Eₘ) hEₘ_comp (φ g₂) hg₂ₘ
          (U₂.map φ) (V₂.map φ) hUV₂ₘ hVU₂ₘ
      exact Matrix.exists_gl_conj_eq_const_of_idempotent_factors Eₘ hEₘ
        U₁ₘ V₁ₘ hU₁V₁ hV₁U₁ U₂ₘ V₂ₘ hU₂V₂ hV₂U₂
    obtain ⟨W, hW⟩ := Matrix.exists_gl_conj_eq_const_of_local E₁ hlocal
    let E₀ : Matrix (Fin m) (Fin m) A := E₁.map (Polynomial.evalRingHom 0)
    have hE₀ : E₀ * E₀ = E₀ := by rw [← matrix_map_mul, hE₁]
    obtain ⟨r, U₀, V₀, hUV₀, hVU₀⟩ := ih E₀ hE₀
    have hconst : (Matrix.constAtZero A).mapMatrix E₁ = E₀.map Polynomial.C := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.constAtZero_def,
        RingHom.comp_apply, E₀]
    let U : Matrix (Fin m) (Fin r) (Polynomial A) := (W⁻¹).1 * U₀.map Polynomial.C
    let V : Matrix (Fin r) (Fin m) (Polynomial A) := V₀.map Polynomial.C * W.1
    have hUV : U * V = E₁ := by
      have hWE₁W : W.1 * E₁ * (W⁻¹).1 = E₀.map Polynomial.C := hW.trans hconst
      calc U * V
          = (W⁻¹).1 * (U₀.map Polynomial.C * V₀.map Polynomial.C) * W.1 := by
              simp only [U, V, Matrix.mul_assoc]
        _ = (W⁻¹).1 * E₀.map Polynomial.C * W.1 := by rw [← matrix_map_mul, hUV₀]
        _ = (W⁻¹).1 * (W.1 * E₁ * (W⁻¹).1) * W.1 := by rw [hWE₁W]
        _ = ((W⁻¹).1 * W.1) * E₁ * ((W⁻¹).1 * W.1) := by simp only [Matrix.mul_assoc]
        _ = E₁ := by rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
    have hVU : V * U = 1 := by
      calc V * U
          = V₀.map Polynomial.C * (W.1 * (W⁻¹).1) * U₀.map Polynomial.C := by
              simp only [U, V, Matrix.mul_assoc]
        _ = V₀.map Polynomial.C * U₀.map Polynomial.C := by rw [Units.mul_inv, Matrix.mul_one]
        _ = 1 := by rw [← matrix_map_mul, hVU₀, matrix_map_one]
    refine ⟨r, U.map eSucc.symm.toRingHom, V.map eSucc.symm.toRingHom, ?_, ?_⟩
    · rw [← matrix_map_mul, hUV]
      refine Matrix.ext fun i j ↦ ?_; simp [E₁]
    · rw [← matrix_map_mul, hVU, matrix_map_one]

/-- **Quillen–Suslin theorem (Serre's problem)** (Quillen 1976; Suslin 1976): every finitely
generated projective module over a polynomial ring `MvPolynomial σ R` in finitely many variables
over a principal ideal domain `R` is free. -/
theorem quillen_suslin {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {σ : Type v} [Finite σ] {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ R) M]
    [Module.Finite (MvPolynomial σ R) M] [Module.Projective (MvPolynomial σ R) M] :
    Module.Free (MvPolynomial σ R) M := by
  obtain ⟨n, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  let eRing : MvPolynomial (Fin n) R ≃+* MvPolynomial σ R :=
    (MvPolynomial.renameEquiv R eσ.symm).toRingEquiv
  let _ : Module (MvPolynomial (Fin n) R) M := Module.compHom M eRing.toRingHom
  have _ : Module.Finite (MvPolynomial (Fin n) R) M := moduleFinite_compHom_of_ringEquiv eRing
  have _ : Module.Projective (MvPolynomial (Fin n) R) M :=
    moduleProjective_compHom_of_ringEquiv eRing
  obtain ⟨m, E, hE, ⟨eM⟩⟩ :=
    exists_idempotent_equiv_of_projective (A := MvPolynomial (Fin n) R) (M := M)
  obtain ⟨r, U, V, hUV, hVU⟩ := quillen_suslin_idempotent n E hE
  have hfreeP : Module.Free (MvPolynomial (Fin n) R) (LinearMap.range E.mulVecLin) :=
    free_of_idempotent_factor E U V hUV hVU
  have hfreeM : Module.Free (MvPolynomial (Fin n) R) M := Module.Free.of_equiv eM.symm
  exact moduleFree_of_compHom_ringEquiv eRing hfreeM

/-- **Serre's problem over a field**: every finitely generated projective module over a polynomial
ring `MvPolynomial σ k` in finitely many variables over a field `k` is free. -/
theorem free_of_projective_mvPolynomial_field {k : Type u} [Field k]
    {σ : Type v} [Finite σ] {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [Module.Finite (MvPolynomial σ k) M] [Module.Projective (MvPolynomial σ k) M] :
    Module.Free (MvPolynomial σ k) M :=
  quillen_suslin

/-- **Quillen–Suslin over $\mathbb{Z}$**: every finitely generated projective module over
`MvPolynomial (Fin n) ℤ` is free. -/
theorem free_of_projective_mvPolynomial_int {n : ℕ}
    {M : Type w} [AddCommGroup M] [Module (MvPolynomial (Fin n) ℤ) M]
    [Module.Finite (MvPolynomial (Fin n) ℤ) M] [Module.Projective (MvPolynomial (Fin n) ℤ) M] :
    Module.Free (MvPolynomial (Fin n) ℤ) M :=
  quillen_suslin

/-- **Univariate Quillen–Suslin over a PID**: every finitely generated projective module over
`Polynomial R`, where `R` is a principal ideal domain, is free. -/
theorem free_of_projective_polynomial_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type w} [AddCommGroup M] [Module (Polynomial R) M]
    [Module.Finite (Polynomial R) M] [Module.Projective (Polynomial R) M] :
    Module.Free (Polynomial R) M := by
  let e : MvPolynomial Unit R ≃+* Polynomial R := (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv
  let _ : Module (MvPolynomial Unit R) M := Module.compHom M e.toRingHom
  have _ : Module.Finite (MvPolynomial Unit R) M := moduleFinite_compHom_of_ringEquiv e
  have _ : Module.Projective (MvPolynomial Unit R) M := moduleProjective_compHom_of_ringEquiv e
  have hfree : Module.Free (MvPolynomial Unit R) M := quillen_suslin
  exact moduleFree_of_compHom_ringEquiv e hfree

/-- Every finitely generated projective module over `MvPolynomial σ R` (with `R` a PID and `σ`
finite) is isomorphic to `Fin r → MvPolynomial σ R` for some finite rank `r : ℕ`. -/
theorem exists_linearEquiv_fin_of_projective_mvPolynomial
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {σ : Type v} [Finite σ] {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ R) M]
    [Module.Finite (MvPolynomial σ R) M] [Module.Projective (MvPolynomial σ R) M] :
    ∃ r : ℕ, Nonempty (M ≃ₗ[MvPolynomial σ R] (Fin r → MvPolynomial σ R)) := by
  have _ : Module.Free (MvPolynomial σ R) M := quillen_suslin
  let b := Module.Free.chooseBasis (MvPolynomial σ R) M
  let ι := Module.Free.ChooseBasisIndex (MvPolynomial σ R) M
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype (MvPolynomial σ R) M
  refine ⟨Fintype.card ι,
    ⟨b.equivFun.trans (LinearEquiv.funCongrLeft _ _ (Fintype.equivFin ι).symm)⟩⟩

/-- Explicit rank cancellation for stably free modules over `MvPolynomial σ R` (with `R` a PID and
`σ` finite): if `M × A^k ≃ₗ[A] A^m`, then `k ≤ m` and `M ≃ₗ[A] A^(m - k)`. -/
theorem stably_free_mvPolynomial_rank_and_equiv
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {σ : Type v} [Finite σ] {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ R) M]
    {k m : ℕ}
    (e : (M × (Fin k → MvPolynomial σ R)) ≃ₗ[MvPolynomial σ R] (Fin m → MvPolynomial σ R)) :
    k ≤ m ∧ Nonempty (M ≃ₗ[MvPolynomial σ R] (Fin (m - k) → MvPolynomial σ R)) := by
  let A := MvPolynomial σ R
  let i : M →ₗ[A] (Fin m → A) := e.toLinearMap.comp (LinearMap.inl A M (Fin k → A))
  let p : (Fin m → A) →ₗ[A] M := (LinearMap.fst A M (Fin k → A)).comp e.symm.toLinearMap
  have hpi : p.comp i = LinearMap.id := by ext x; simp [i, p]
  have _ : Module.Finite A M :=
    Module.Finite.of_surjective p (Function.LeftInverse.surjective fun x ↦
      LinearMap.congr_fun hpi x)
  have _ : Module.Projective A M := Module.Projective.of_split i p hpi
  have _ : Module.Free A M := quillen_suslin
  have hfin : Module.finrank A M + k = m := by
    have h1 := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    exact h1
  obtain ⟨r, ⟨er⟩⟩ :=
    exists_linearEquiv_fin_of_projective_mvPolynomial (R := R) (σ := σ) (M := M)
  have hr : r = m - k := by
    have h2 : Module.finrank A M = r := by simpa [A, Module.finrank_fin_fun] using er.finrank_eq
    omega
  exact ⟨by omega, ⟨er.trans (LinearEquiv.funCongrLeft A A (finCongr hr.symm))⟩⟩

/-- Every stably free module over `MvPolynomial σ R` (with `R` a PID and `σ` finite) is free. -/
theorem free_of_stably_free_mvPolynomial
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {σ : Type v} [Finite σ] {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ R) M]
    {k m : ℕ}
    (e : (M × (Fin k → MvPolynomial σ R)) ≃ₗ[MvPolynomial σ R] (Fin m → MvPolynomial σ R)) :
    Module.Free (MvPolynomial σ R) M := by
  obtain ⟨_, ⟨e'⟩⟩ := stably_free_mvPolynomial_rank_and_equiv e
  exact Module.Free.of_equiv e'.symm

/-- **Suslin's unimodular row completion**: every unimodular row
`v : Fin (r + 1) → MvPolynomial σ R` (with `R` a PID and `σ` finite), witnessed by
`∑ i, v i * w i = 1`, is the first row of an invertible matrix
`U : Matrix.GeneralLinearGroup (Fin (r + 1)) (MvPolynomial σ R)`. -/
theorem exists_gl_first_row_eq_of_unimodular
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {σ : Type v} [Finite σ] {r : ℕ}
    (v w : Fin (r + 1) → MvPolynomial σ R) (hvw : ∑ i, v i * w i = 1) :
    ∃ U : Matrix.GeneralLinearGroup (Fin (r + 1)) (MvPolynomial σ R),
      ∀ j, U.1 0 j = v j := by
  let A := MvPolynomial σ R
  let φ : (Fin (r + 1) → A) →ₗ[A] A :=
    { toFun x := ∑ i, v i * x i
      map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' a x := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
  let s : A →ₗ[A] (Fin (r + 1) → A) :=
    { toFun a i := a * w i
      map_add' a b := by ext i; simp [add_mul]
      map_smul' a b := by ext i; simp [mul_assoc] }
  have hφs : φ.comp s = LinearMap.id := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, φ, s, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ i, v i * (a * w i) = a * ∑ i, v i * w i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = a := by rw [hvw, mul_one]
  let retract : (Fin (r + 1) → A) →ₗ[A] LinearMap.ker φ :=
    (LinearMap.id - s.comp φ).codRestrict (LinearMap.ker φ) fun x ↦ by
      have hcomp : φ (s (φ x)) = φ x := LinearMap.congr_fun hφs (φ x)
      simp [LinearMap.mem_ker, hcomp]
  let ψ : (LinearMap.ker φ × A) ≃ₗ[A] (Fin (r + 1) → A) :=
    LinearEquiv.ofLinearMap
      (LinearMap.coprod (Submodule.subtype (LinearMap.ker φ)) s)
      (LinearMap.prod retract φ)
      (LinearMap.ext fun x ↦ by simp [retract])
      (LinearMap.ext fun ⟨⟨x, hx⟩, b⟩ ↦ by
        have hcomp : φ (s b) = b := LinearMap.congr_fun hφs b
        ext <;> simp [retract, LinearMap.mem_ker.mp hx, hcomp])
  let e1 : (LinearMap.ker φ × (Fin 1 → A)) ≃ₗ[A] (Fin (r + 1) → A) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl A _) (LinearEquiv.funUnique (Fin 1) A A)).trans ψ
  obtain ⟨_, ⟨ek⟩⟩ := stably_free_mvPolynomial_rank_and_equiv e1
  let ek' : LinearMap.ker φ ≃ₗ[A] (Fin r → A) :=
    ek.trans (LinearEquiv.funCongrLeft A A (finCongr (Nat.add_sub_cancel r 1).symm))
  let split0 : (Fin (r + 1) → A) ≃ₗ[A] ((Fin r → A) × A) :=
    { toFun y := (Fin.tail y, y 0)
      invFun p := Fin.cons p.2 p.1
      left_inv y := Fin.cons_self_tail y
      right_inv p := by ext <;> simp
      map_add' x y := by ext <;> simp [Fin.tail]
      map_smul' a x := by ext <;> simp [Fin.tail] }
  let e : (Fin (r + 1) → A) ≃ₗ[A] (Fin (r + 1) → A) :=
    split0.trans ((ek'.symm.prodCongr (LinearEquiv.refl A A)).trans ψ)
  have hφe : ∀ y : Fin (r + 1) → A, φ (e y) = y 0 := fun y ↦ by
    have hcomp : φ (s (y 0)) = y 0 := LinearMap.congr_fun hφs (y 0)
    change φ ((ek'.symm (Fin.tail y)).1 + s (y 0)) = y 0
    rw [map_add, LinearMap.mem_ker.mp (ek'.symm (Fin.tail y)).2, zero_add, hcomp]
  have hesymm0 : ∀ x : Fin (r + 1) → A, e.symm x 0 = φ x := fun x ↦ by
    rw [← hφe (e.symm x), e.apply_symm_apply]
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) A := LinearMap.toMatrix' e.symm.toLinearMap
  let Minv : Matrix (Fin (r + 1)) (Fin (r + 1)) A := LinearMap.toMatrix' e.toLinearMap
  have hMM : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hMinvM : Minv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  refine ⟨⟨M, Minv, hMM, hMinvM⟩, fun j ↦ ?_⟩
  change LinearMap.toMatrix' e.symm.toLinearMap 0 j = v j
  rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap, hesymm0]
  simp [φ, Pi.single_apply]

end QuillenSuslin

end MvPolynomial

end
