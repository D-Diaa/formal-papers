module

public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Sullivan's Simplicial Polynomial de Rham Forms $A_{\mathrm{PL}}$ and Simplicial Extendability

This module constructs Sullivan's contravariant simplicial commutative differential graded algebra
$A_{\mathrm{PL},\bullet}$ of polynomial differential forms (`RationalHomotopy.aplSimplex`,
`RationalHomotopy.aplSimplicialCdga`), the global contravariant polynomial de Rham functor
$A_{\mathrm{PL}}(X)$ on simplicial sets (`RationalHomotopy.aplForms`,
`RationalHomotopy.aplFormsMap`), and proves simplicial boundary extendability
(`RationalHomotopy.aplSimplex_isExtendable`) over any commutative ring `K` under standard Lean
axioms, following Sullivan (*Publ. Math. IHÉS* 47 (1977), §7) and Félix–Halperin–Thomas (*Rational
Homotopy Theory*, GTM 205, 2001, §10(c), Lemma 10.7).

## Main declarations

* `RationalHomotopy.aplSimplex`: polynomial de Rham CDGA $(A_{\mathrm{PL}})_n \cong
  \Lambda(t_1, \dots, t_n, dt_1, \dots, dt_n)$ on the standard $n$-simplex.
* `RationalHomotopy.baryCoord`, `RationalHomotopy.aplPullback`,
  `RationalHomotopy.aplSimplicialCdga`: barycentric coordinates summing to $1$, contravariant
  simplicial pullbacks, and the simplicial CDGA object in `CategoryTheory.SimplicialObject`.
* `RationalHomotopy.aplForms`, `RationalHomotopy.aplFormsMap`,
  `RationalHomotopy.aplBoundaryRestrict`: global polynomial de Rham cochain CDGA
  $A_{\mathrm{PL}}(X)$ on `X : SSet`, contravariant pullback along simplicial maps, and
  restriction to $\partial \Delta^n$.
* `RationalHomotopy.aplSimplex_isExtendable`: surjectivity of boundary restriction
  $(A_{\mathrm{PL}})_n^p \to A_{\mathrm{PL}}(\partial \Delta^n)^p$ for every $n \ge 0$ and
  $p \in \mathbb{Z}$.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum Simplicial

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

/-! ### 1. Simplex Polynomial de Rham CDGA $(A_{\mathrm{PL}})_n$ and Barycentric Coordinates -/

section SimplexCdga

/-- Generator module `(Fin n →₀ K) × (Fin n →₀ K)` of affine coordinates $t_1, \dots, t_n$ (degree
`0`) and differentials $dt_1, \dots, dt_n$ (degree `1`) on $\Delta^n$. -/
abbrev aplCoordGen (K : Type u) [CommRing K] (n : ℕ) : Type u :=
  (Fin n →₀ K) × (Fin n →₀ K)

/-- Internal grading on `aplCoordGen K n` placing coordinates in degree `0` and differentials in
degree `1`. -/
abbrev aplCoordGrading (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.InternalGrading K (aplCoordGen K n) ℤ :=
  (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (0 : ℤ))).prod
    (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (1 : ℤ)))

theorem aplCoordGrading_def (K : Type u) [CommRing K] (n : ℕ) :
    aplCoordGrading K n =
      (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (0 : ℤ))).prod
        (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (1 : ℤ))) :=
  rfl

theorem aplCoordGrading_piece_of_ne (K : Type u) [CommRing K] (n : ℕ) {p : ℤ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (aplCoordGrading K n).piece p = ⊥ := by
  rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece]
  have h0 : (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (0 : ℤ))).piece p = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; refine Finsupp.ext fun i ↦ ?_
    by_contra hne
    exact hp0 ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hv) i hne).symm
  have h1 : (TauCeti.InternalGrading.finsupp K (fun _ : Fin n ↦ (1 : ℤ))).piece p = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; refine Finsupp.ext fun i ↦ ?_
    by_contra hne
    exact hp1 ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hw) i hne).symm
  rw [h0, h1, Submodule.prod_bot]

theorem signedSymPiece_eq_bot_of_generator_neg {K V : Type u} [CommRing K]
    [AddCommGroup V] [Module K V] (G : TauCeti.InternalGrading K V ℤ)
    (hneg : ∀ ⦃q : ℤ⦄, q < 0 → G.piece q = ⊥) {p : ℤ} (hp : p < 0) :
    TauCeti.signedSymPiece G p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro a ha
  refine TauCeti.SignedSym.homogeneous_induction G
    (P := fun q x ↦ q < 0 → x = 0)
    (fun h ↦ absurd h (by omega))
    (fun q x hx hq ↦ by rw [eq_zero_of_mem_bot (hneg hq) hx, map_zero])
    (fun q r u v hu hv hqr ↦ by
      rcases lt_or_ge q 0 with hq | hq
      · rw [hu hq, zero_mul]
      · rw [hv (by omega), mul_zero])
    (fun _ _ ↦ rfl)
    (fun _ _ _ hu hv hq ↦ by rw [hu hq, hv hq, add_zero])
    (fun _ c _ hu hq ↦ by rw [hu hq, smul_zero])
    ha hp

/-- Generator differential `(v, w) ↦ generator (0, v)` sending $t_r \mapsto dt_r$ and
$dt_r \mapsto 0$. -/
def aplGenDiff (K : Type u) [CommRing K] (n : ℕ) :
    aplCoordGen K n →ₗ[K] TauCeti.SignedSym (aplCoordGrading K n) :=
  (TauCeti.SignedSym.generator (aplCoordGrading K n)).comp
    ((LinearMap.inr K (Fin n →₀ K) (Fin n →₀ K)).comp
      (LinearMap.fst K (Fin n →₀ K) (Fin n →₀ K)))

@[simp]
theorem aplGenDiff_apply (K : Type u) [CommRing K] (n : ℕ) (z : aplCoordGen K n) :
    aplGenDiff K n z = TauCeti.SignedSym.generator (aplCoordGrading K n) (0, z.1) := rfl

theorem isHomogeneous_aplGenDiff (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (aplGenDiff K n)
      (aplCoordGrading K n).piece (TauCeti.signedSymPiece (aplCoordGrading K n)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨v, w⟩ hz ↦ by
    rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_add, aplGenDiff_apply]
      refine TauCeti.generator_mem_signedSymPiece _ ?_
      rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
      exact ⟨zero_mem _, TauCeti.InternalGrading.mem_finsupp_piece_iff.mpr fun _ _ ↦ rfl⟩
    · have hv0 : v = 0 := by
        refine Finsupp.ext fun i ↦ ?_
        by_contra hne
        exact hp0 ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.1) i hne).symm
      rw [aplGenDiff_apply, hv0, Prod.mk_zero_zero, map_zero]
      exact zero_mem _

theorem isDGAlgebra_aplGenDiff (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.IsDGAlgebra (TauCeti.signedSymPiece (aplCoordGrading K n))
      (TauCeti.SignedSym.liftDerivation (aplGenDiff K n)
        (isHomogeneous_aplGenDiff K n) (uzpow_one (-1))) :=
  (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff (isHomogeneous_aplGenDiff K n)).mpr
    fun ⟨v, _⟩ ↦ by
      rw [aplGenDiff_apply, TauCeti.SignedSym.liftDerivation_generator, aplGenDiff_apply,
        Prod.mk_zero_zero, map_zero]

theorem aplSimplex_piece_neg (K : Type u) [CommRing K] (n : ℕ) {p : ℤ} (hp : p < 0) :
    TauCeti.signedSymPiece (aplCoordGrading K n) p = ⊥ :=
  signedSymPiece_eq_bot_of_generator_neg (aplCoordGrading K n)
    (fun _ _ ↦ aplCoordGrading_piece_of_ne K n (by omega) (by omega)) hp

/-- The polynomial de Rham cochain CDGA $(A_{\mathrm{PL}})_n \cong
\Lambda(t_1, \dots, t_n, dt_1, \dots, dt_n)$ on the standard $n$-simplex over `K`. -/
def aplSimplex (K : Type u) [CommRing K] (n : ℕ) : CochainCDGA K where
  Carrier := TauCeti.SignedSym (aplCoordGrading K n)
  piece := TauCeti.signedSymPiece (aplCoordGrading K n)
  d := TauCeti.SignedSym.liftDerivation (aplGenDiff K n)
    (isHomogeneous_aplGenDiff K n) (uzpow_one (-1))
  isCommDG := ⟨isDGAlgebra_aplGenDiff K n,
    instIsGradedCommutativeSignedSymPiece (aplCoordGrading K n)⟩
  piece_neg _ hp := aplSimplex_piece_neg K n hp

/-- Affine coordinate $t_{r+1}$ (`r : Fin n`) in degree `0` of `aplSimplex K n`. -/
def aplAffineCoord (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) : (aplSimplex K n).Carrier :=
  TauCeti.SignedSym.generator (aplCoordGrading K n) (Finsupp.single r 1, 0)

/-- Affine differential $dt_{r+1}$ (`r : Fin n`) in degree `1` of `aplSimplex K n`. -/
def aplAffineDiff (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) : (aplSimplex K n).Carrier :=
  TauCeti.SignedSym.generator (aplCoordGrading K n) (0, Finsupp.single r 1)

theorem aplAffineCoord_mem (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) :
    aplAffineCoord K n r ∈ (aplSimplex K n).piece 0 := by
  refine TauCeti.generator_mem_signedSymPiece _ ?_
  rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
  exact ⟨TauCeti.InternalGrading.single_mem_finsupp_piece r 1, zero_mem _⟩

theorem aplAffineDiff_mem (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) :
    aplAffineDiff K n r ∈ (aplSimplex K n).piece 1 := by
  refine TauCeti.generator_mem_signedSymPiece _ ?_
  rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
  exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece r 1⟩

@[simp]
theorem d_aplAffineCoord (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) :
    (aplSimplex K n).d (aplAffineCoord K n r) = aplAffineDiff K n r := by
  change TauCeti.SignedSym.liftDerivation (aplGenDiff K n)
    (isHomogeneous_aplGenDiff K n) (uzpow_one (-1))
    (TauCeti.SignedSym.generator _ (Finsupp.single r 1, 0)) = _
  rw [TauCeti.SignedSym.liftDerivation_generator]; rfl

@[simp]
theorem d_aplAffineDiff (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) :
    (aplSimplex K n).d (aplAffineDiff K n r) = 0 := by
  change TauCeti.SignedSym.liftDerivation (aplGenDiff K n)
    (isHomogeneous_aplGenDiff K n) (uzpow_one (-1))
    (TauCeti.SignedSym.generator _ (0, Finsupp.single r 1)) = 0
  rw [TauCeti.SignedSym.liftDerivation_generator, aplGenDiff_apply, Prod.mk_zero_zero, map_zero]

/-- The $i$-th barycentric coordinate $t_i \in (A_{\mathrm{PL}})_n^0$ (`i : Fin (n + 1)`), defined
by $t_0 = 1 - \sum_{r=1}^n t_r$ and $t_{r+1} = \text{aplAffineCoord } r$. -/
def baryCoord (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) : (aplSimplex K n).Carrier :=
  Fin.cases (1 - ∑ r : Fin n, aplAffineCoord K n r) (aplAffineCoord K n) i

@[simp]
theorem baryCoord_zero (K : Type u) [CommRing K] (n : ℕ) :
    baryCoord K n 0 = 1 - ∑ r : Fin n, aplAffineCoord K n r :=
  Fin.cases_zero

@[simp]
theorem baryCoord_succ (K : Type u) [CommRing K] (n : ℕ) (r : Fin n) :
    baryCoord K n r.succ = aplAffineCoord K n r :=
  Fin.cases_succ r

theorem baryCoord_mem (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    baryCoord K n i ∈ (aplSimplex K n).piece 0 := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · rw [baryCoord_zero]
    exact sub_mem SetLike.GradedOne.one_mem
      (Submodule.sum_mem _ fun r _ ↦ aplAffineCoord_mem K n r)
  · rw [baryCoord_succ]; exact aplAffineCoord_mem K n r

@[simp]
theorem sum_baryCoord_eq_one (K : Type u) [CommRing K] (n : ℕ) :
    ∑ i : Fin (n + 1), baryCoord K n i = 1 := by
  rw [Fin.sum_univ_succ, baryCoord_zero]
  simp [baryCoord_succ]

/-! ### 2. Contravariant Pullbacks, `aplSimplicialCdga`, and `aplForms` on `SSet` -/

/-- Sum of barycentric coordinates on $\Delta^m$ over the fiber $\theta^{-1}(j)$ of any map
$\theta : \mathrm{Fin}(m+1) \to \mathrm{Fin}(n+1)$. -/
def baryPullSum (K : Type u) [CommRing K] {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1))
    (j : Fin (n + 1)) : (aplSimplex K m).Carrier :=
  ∑ a : Fin (m + 1), if θ a = j then baryCoord K m a else 0

private theorem baryPullSum_mem (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    baryPullSum K θ j ∈ (aplSimplex K m).piece 0 := by
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  split_ifs
  · exact baryCoord_mem K m a
  · exact zero_mem _

private theorem sum_baryPullSum_eq_one (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) :
    ∑ j : Fin (n + 1), baryPullSum K θ j = 1 := by
  dsimp only [baryPullSum]
  rw [Finset.sum_comm]
  have h1 : ∀ a : Fin (m + 1),
      (∑ j : Fin (n + 1), if θ a = j then baryCoord K m a else 0) = baryCoord K m a := fun a ↦ by
    rw [Finset.sum_eq_single (θ a)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ (θ a)) hnot
  simp_rw [h1]
  exact sum_baryCoord_eq_one K m

/-- Generator linear map sending affine coordinates and differentials of `(A_PL)_n` to their
simplicial pullbacks along `θ : Fin (m + 1) → Fin (n + 1)`. -/
def aplPullGenMap (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) :
    aplCoordGen K n →ₗ[K] (aplSimplex K m).Carrier :=
  LinearMap.coprod
    (Finsupp.linearCombination K fun r : Fin n ↦ baryPullSum K θ r.succ)
    (Finsupp.linearCombination K fun r : Fin n ↦ (aplSimplex K m).d (baryPullSum K θ r.succ))

theorem isHomogeneous_aplPullGenMap (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) :
    TauCeti.LinearMap.IsHomogeneous (aplPullGenMap K θ)
      (aplCoordGrading K n).piece (aplSimplex K m).piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨v, w⟩ hz ↦ by
    have hz_orig := hz
    rw [add_zero]
    rw [aplCoordGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    rcases eq_or_ne p 0 with rfl | hp0
    · have hw0 : w = 0 := by
        refine Finsupp.ext fun i ↦ ?_
        by_contra hne
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.2) i hne
        omega
      rw [aplPullGenMap, LinearMap.coprod_apply, hw0, map_zero, add_zero,
        Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (baryPullSum_mem K θ r.succ)
    · rcases eq_or_ne p 1 with rfl | hp1
      · have hv0 : v = 0 := by
          refine Finsupp.ext fun i ↦ ?_
          by_contra hne
          have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hz.1) i hne
          omega
        rw [aplPullGenMap, LinearMap.coprod_apply, hv0, map_zero, zero_add,
          Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
        simpa using (aplSimplex K m).isDG.map_mem (baryPullSum_mem K θ r.succ)
      · have hz0 : (v, w) = 0 :=
          eq_zero_of_mem_bot (aplCoordGrading_piece_of_ne K n hp0 hp1) hz_orig
        rw [hz0, map_zero]; exact zero_mem _

theorem aplPullGenMap_comm_d (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) (z : aplCoordGen K n) :
    (aplSimplex K m).d (aplPullGenMap K θ z) =
      cdgaGradedLift (aplCoordGrading K n) (aplSimplex K m)
        (aplPullGenMap K θ) (isHomogeneous_aplPullGenMap K θ) (aplGenDiff K n z) := by
  rcases z with ⟨v, w⟩
  rw [aplGenDiff_apply, cdgaGradedLift_generator, aplPullGenMap, LinearMap.coprod_apply,
    LinearMap.coprod_apply, map_zero, zero_add, map_add, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum]
  have hw_d0 : (w.sum fun r c ↦
      (aplSimplex K m).d (c • (aplSimplex K m).d (baryPullSum K θ r.succ))) = 0 := by
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [map_smul, (aplSimplex K m).isDG.sq_zero, smul_zero]
  rw [hw_d0, add_zero, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _

/-- Contravariant CDGA pullback $\theta^* : (A_{\mathrm{PL}})_n \to (A_{\mathrm{PL}})_m$ induced by
any vertex map $\theta : \mathrm{Fin}(m+1) \to \mathrm{Fin}(n+1)$. -/
def aplPullback (K : Type u) [CommRing K] {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) :
    (aplSimplex K n).Hom (aplSimplex K m) :=
  cdgaDGLift (isDGAlgebra_aplGenDiff K n) (aplSimplex K m)
    (aplPullGenMap K θ) (isHomogeneous_aplPullGenMap K θ) (aplPullGenMap_comm_d K θ)

@[simp]
theorem aplPullback_affineCoord (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) (r : Fin n) :
    aplPullback K θ (aplAffineCoord K n r) = baryPullSum K θ r.succ := by
  change cdgaGradedLift _ (aplSimplex K m) (aplPullGenMap K θ) _
    (TauCeti.SignedSym.generator _ (Finsupp.single r 1, 0)) = _
  rw [cdgaGradedLift_generator, aplPullGenMap, LinearMap.coprod_apply, map_zero, add_zero,
    Finsupp.linearCombination_single, one_smul]

@[simp]
theorem aplPullback_baryCoord (K : Type u) [CommRing K] {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    aplPullback K θ (baryCoord K n j) = baryPullSum K θ j := by
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · rw [baryCoord_zero, map_sub, map_one, map_sum]
    simp_rw [aplPullback_affineCoord]
    have htot := sum_baryPullSum_eq_one K θ
    rw [Fin.sum_univ_succ] at htot
    exact (eq_sub_of_add_eq htot).symm
  · rw [baryCoord_succ, aplPullback_affineCoord]

private theorem aplSimplex_hom_ext {K : Type u} [CommRing K] {n : ℕ} {B : CochainCDGA K}
    {f g : (aplSimplex K n).Hom B}
    (hcoord : ∀ r : Fin n, f (aplAffineCoord K n r) = g (aplAffineCoord K n r)) :
    f = g := by
  refine TauCeti.DGAlgHom.ext fun a ↦ ?_
  let f' : TauCeti.SignedSym (aplCoordGrading K n) →ₐ[K] B.Carrier :=
    f.toGradedAlgHom.toAlgHom
  let g' : TauCeti.SignedSym (aplCoordGrading K n) →ₐ[K] B.Carrier :=
    g.toGradedAlgHom.toAlgHom
  have halg : f' = g' :=
    TauCeti.SignedSym.hom_ext (aplCoordGrading K n) fun ⟨v, w⟩ ↦ by
      have hsplit : (v, w) = (v, 0) + (0, w) := by ext <;> simp
      have hv_eq : ∀ u : Fin n →₀ K,
          f' (TauCeti.SignedSym.generator (aplCoordGrading K n) (u, 0)) =
          g' (TauCeti.SignedSym.generator (aplCoordGrading K n) (u, 0)) := fun u ↦ by
        induction u using Finsupp.induction_linear with
        | zero =>
          rw [Prod.mk_zero_zero, map_zero, map_zero, map_zero]
        | add u₁ u₂ hu₁ hu₂ =>
          have hadd : (u₁ + u₂, (0 : Fin n →₀ K)) = (u₁, 0) + (u₂, 0) := by ext <;> simp
          rw [hadd, map_add (TauCeti.SignedSym.generator _), map_add f', map_add g', hu₁, hu₂]
        | single r c =>
          have hsmul : (Finsupp.single r c, (0 : Fin n →₀ K)) =
              c • (Finsupp.single r (1 : K), (0 : Fin n →₀ K)) := by ext <;> simp
          rw [hsmul, map_smul (TauCeti.SignedSym.generator _), map_smul f', map_smul g']
          exact congrArg (c • ·) (hcoord r)
      have hw_eq : ∀ u : Fin n →₀ K,
          f' (TauCeti.SignedSym.generator (aplCoordGrading K n) (0, u)) =
          g' (TauCeti.SignedSym.generator (aplCoordGrading K n) (0, u)) := fun u ↦ by
        let u₀ : (aplSimplex K n).Carrier :=
          TauCeti.SignedSym.generator (aplCoordGrading K n) (u, 0)
        have hd_u : TauCeti.SignedSym.generator (aplCoordGrading K n) (0, u) =
            (aplSimplex K n).d u₀ := by
          change _ = TauCeti.SignedSym.liftDerivation (aplGenDiff K n) _ _ _
          rw [TauCeti.SignedSym.liftDerivation_generator]; rfl
        change f (TauCeti.SignedSym.generator (aplCoordGrading K n) (0, u)) =
          g (TauCeti.SignedSym.generator (aplCoordGrading K n) (0, u))
        rw [hd_u, ← f.map_d u₀, ← g.map_d u₀]
        exact congrArg B.d (hv_eq u)
      rw [hsplit, map_add (TauCeti.SignedSym.generator _), map_add f', map_add g',
        hv_eq v, hw_eq w]
  exact AlgHom.congr_fun halg a

@[simp]
theorem aplPullback_id (K : Type u) [CommRing K] (n : ℕ) :
    aplPullback K (id : Fin (n + 1) → Fin (n + 1)) =
      TauCeti.DGAlgHom.id (aplSimplex K n).isDG := by
  refine aplSimplex_hom_ext fun r ↦ ?_
  rw [aplPullback_affineCoord, TauCeti.DGAlgHom.id_apply]
  dsimp only [baryPullSum, id]
  rw [Finset.sum_eq_single r.succ]
  · simp [baryCoord_succ]
  · intro a _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ r.succ) hnot

theorem aplPullback_comp (K : Type u) [CommRing K] {l m n : ℕ}
    (θ : Fin (l + 1) → Fin (m + 1)) (ψ : Fin (m + 1) → Fin (n + 1)) :
    aplPullback K (ψ ∘ θ) = (aplPullback K θ).comp (aplPullback K ψ) := by
  refine aplSimplex_hom_ext fun r ↦ ?_
  rw [TauCeti.DGAlgHom.comp_apply, aplPullback_affineCoord, aplPullback_affineCoord]
  dsimp only [baryPullSum, Function.comp_apply]
  rw [map_sum]
  have h1 : ∀ b : Fin (m + 1),
      aplPullback K θ (if ψ b = r.succ then baryCoord K m b else 0) =
        ∑ a : Fin (l + 1), if ψ b = r.succ ∧ θ a = b then baryCoord K l a else 0 := fun b ↦ by
    split_ifs with hψ
    · rw [aplPullback_baryCoord]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [hψ]
    · rw [map_zero]
      exact (Finset.sum_eq_zero fun a _ ↦ by simp [hψ]).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (θ a)]
  · simp
  · intro b _ hne; split_ifs with h <;> [exact absurd h.2.symm hne; rfl]
  · intro hnot; exact absurd (Finset.mem_univ (θ a)) hnot

/-- Category instance on `CochainCDGA K` with graded DG algebra homomorphisms as morphisms. -/
instance instCategoryCochainCDGA (K : Type u) [CommRing K] : Category (CochainCDGA K) where
  Hom A B := A.Hom B
  id A := TauCeti.DGAlgHom.id A.isDG
  comp f g := g.comp f
  id_comp _ := by ext x; simp
  comp_id _ := by ext x; simp
  assoc _ _ _ := by ext x; simp

/-- Sullivan's simplicial polynomial de Rham CDGA $A_{\mathrm{PL},\bullet}$ packaged as a
`CategoryTheory.SimplicialObject (CochainCDGA K)`. -/
def aplSimplicialCdga (K : Type u) [CommRing K] :
    CategoryTheory.SimplicialObject (CochainCDGA K) where
  obj Δ := aplSimplex K Δ.unop.len
  map f := aplPullback K f.unop.toOrderHom
  map_id Δ := aplPullback_id K Δ.unop.len
  map_comp f g := aplPullback_comp K g.unop.toOrderHom f.unop.toOrderHom

/-- Ambient product algebra `∀ n : ℕ, X _⦋n⦌ → (aplSimplex K n).Carrier` of raw simplicial cochains
on `X : SSet.{u}`. -/
abbrev AplRawCarrier (K : Type u) [CommRing K] (X : SSet.{u}) : Type u :=
  ∀ n : ℕ, X _⦋n⦌ → (aplSimplex K n).Carrier

/-- Homogeneous degree-`p` compatible polynomial differential forms on `X : SSet.{u}`. -/
def aplCompatPiece (K : Type u) [CommRing K] (X : SSet.{u}) (p : ℤ) :
    Submodule K (AplRawCarrier K X) where
  carrier := {ω | (∀ (n : ℕ) (σ : X _⦋n⦌), ω n σ ∈ (aplSimplex K n).piece p) ∧
    ∀ ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : X _⦋n⦌),
      aplPullback K θ.toOrderHom (ω n σ) = ω m (X.map θ.op σ)}
  zero_mem' := ⟨fun _ _ ↦ zero_mem _, fun _ _ _ _ ↦ map_zero _⟩
  add_mem' {ω₁ ω₂} h₁ h₂ := ⟨fun n σ ↦ add_mem (h₁.1 n σ) (h₂.1 n σ),
    fun _ _ θ σ ↦ by simp [map_add, h₁.2 θ σ, h₂.2 θ σ]⟩
  smul_mem' c {ω} h := ⟨fun n σ ↦ Submodule.smul_mem _ c (h.1 n σ),
    fun _ _ θ σ ↦ by simp [map_smul, h.2 θ σ]⟩

theorem one_mem_aplCompatPiece (K : Type u) [CommRing K] (X : SSet.{u}) :
    (1 : AplRawCarrier K X) ∈ aplCompatPiece K X 0 :=
  ⟨fun _ _ ↦ SetLike.GradedOne.one_mem, fun _ _ _ _ ↦ map_one _⟩

theorem mul_mem_aplCompatPiece (K : Type u) [CommRing K] (X : SSet.{u}) {p q : ℤ}
    {ω₁ ω₂ : AplRawCarrier K X} (h₁ : ω₁ ∈ aplCompatPiece K X p)
    (h₂ : ω₂ ∈ aplCompatPiece K X q) :
    ω₁ * ω₂ ∈ aplCompatPiece K X (p + q) :=
  ⟨fun n σ ↦ SetLike.mul_mem_graded (h₁.1 n σ) (h₂.1 n σ),
    fun _ _ θ σ ↦ by simp [map_mul, h₁.2 θ σ, h₂.2 θ σ]⟩

theorem aplFormsSubalgebra_mul_mem (K : Type u) [CommRing K] (X : SSet.{u})
    (a b : AplRawCarrier K X) (ha : a ∈ ⨆ p : ℤ, aplCompatPiece K X p)
    (hb : b ∈ ⨆ p : ℤ, aplCompatPiece K X p) :
    a * b ∈ ⨆ p : ℤ, aplCompatPiece K X p := by
  have hleft : ∀ p : ℤ, ∀ u ∈ aplCompatPiece K X p,
      (⨆ q : ℤ, aplCompatPiece K X q) ≤
        (⨆ r : ℤ, aplCompatPiece K X r).comap (LinearMap.mulLeft K u) :=
    fun p u hu ↦ iSup_le fun q _ hv ↦
      Submodule.mem_iSup_of_mem (p + q) (mul_mem_aplCompatPiece K X hu hv)
  have hright : (⨆ p : ℤ, aplCompatPiece K X p) ≤
      (⨆ r : ℤ, aplCompatPiece K X r).comap (LinearMap.mulRight K b) :=
    iSup_le fun p u hu ↦ hleft p u hu hb
  exact hright ha

/-- Subalgebra of `AplRawCarrier K X` generated by all homogeneous compatible polynomial forms
$\bigoplus_{p \in \mathbb{Z}} A_{\mathrm{PL}}^p(X)$. -/
def aplFormsSubalgebra (K : Type u) [CommRing K] (X : SSet.{u}) :
    Subalgebra K (AplRawCarrier K X) :=
  Submodule.toSubalgebra (⨆ p : ℤ, aplCompatPiece K X p)
    (Submodule.mem_iSup_of_mem 0 (one_mem_aplCompatPiece K X))
    (aplFormsSubalgebra_mul_mem K X)

/-- Homogeneous cochain piece $A_{\mathrm{PL}}^p(X)$ inside `aplFormsSubalgebra K X`. -/
def aplFormsPiece (K : Type u) [CommRing K] (X : SSet.{u}) (p : ℤ) :
    Submodule K (aplFormsSubalgebra K X) :=
  (aplCompatPiece K X p).comap (aplFormsSubalgebra K X).toSubmodule.subtype

theorem isInternal_aplFormsPiece (K : Type u) [CommRing K] (X : SSet.{u}) :
    DirectSum.IsInternal (aplFormsPiece K X) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun p ↦ disjoint_iff_inf_le.mpr fun ω ⟨hωp, hω_sup⟩ ↦ ?_, ?_⟩
  · rw [Submodule.mem_bot]
    refine Subtype.ext (funext fun n ↦ funext fun σ ↦ ?_)
    let evalLM : (aplFormsSubalgebra K X) →ₗ[K] (aplSimplex K n).Carrier :=
      { toFun := fun f ↦ f.1 n σ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hmem_p : ω.1 n σ ∈ (aplSimplex K n).piece p := hωp.1 n σ
    let Sub : Submodule K (aplFormsSubalgebra K X) :=
      ⨆ (q : ℤ) (_ : q ≠ p), aplFormsPiece K X q
    have hsub_le : Sub.map evalLM ≤ ⨆ (q : ℤ) (_ : q ≠ p), (aplSimplex K n).piece q := by
      dsimp only [Sub]
      rw [Submodule.map_iSup]
      refine iSup_mono fun q ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_mono fun _ ↦ ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hf.1 n σ
    have hmem_sup : ω.1 n σ ∈ ⨆ (q : ℤ) (_ : q ≠ p), (aplSimplex K n).piece q :=
      hsub_le (Submodule.mem_map_of_mem hω_sup)
    have hindep := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (aplSimplex K n).piece).mp (TauCeti.isInternal_signedSymPiece _)).1
    have hbot_mem : ω.1 n σ ∈ (⊥ : Submodule K (aplSimplex K n).Carrier) :=
      disjoint_iff_inf_le.mp (iSupIndep_def.mp hindep p) ⟨hmem_p, hmem_sup⟩
    rwa [Submodule.mem_bot] at hbot_mem
  · rw [eq_top_iff]; intro ω _
    let valLM := (aplFormsSubalgebra K X).toSubmodule.subtype
    have hle : (⨆ p : ℤ, aplCompatPiece K X p) ≤
        (⨆ q : ℤ, aplFormsPiece K X q).map valLM :=
      iSup_le fun p u hu ↦
        ⟨⟨u, Submodule.mem_iSup_of_mem p hu⟩, Submodule.mem_iSup_of_mem p hu, rfl⟩
    obtain ⟨η, hη, hval⟩ := hle ω.2
    exact Subtype.ext hval ▸ hη

instance instGradedMonoidAplFormsPiece (K : Type u) [CommRing K] (X : SSet.{u}) :
    SetLike.GradedMonoid (aplFormsPiece K X) where
  one_mem := one_mem_aplCompatPiece K X
  mul_mem _ _ _ _ ha hb := mul_mem_aplCompatPiece K X ha hb

instance instGradedAlgebraAplFormsPiece (K : Type u) [CommRing K] (X : SSet.{u}) :
    GradedAlgebra (aplFormsPiece K X) :=
  (isInternal_aplFormsPiece K X).gradedAlgebra

/-- Pointwise exterior differential on the ambient product `AplRawCarrier K X`. -/
def aplRawDiff (K : Type u) [CommRing K] (X : SSet.{u}) :
    AplRawCarrier K X →ₗ[K] AplRawCarrier K X where
  toFun ω n σ := (aplSimplex K n).d (ω n σ)
  map_add' ω₁ ω₂ := funext fun n ↦ funext fun σ ↦ map_add _ (ω₁ n σ) (ω₂ n σ)
  map_smul' c ω := funext fun n ↦ funext fun σ ↦ map_smul _ c (ω n σ)

theorem aplRawDiff_mem_compatPiece (K : Type u) [CommRing K] (X : SSet.{u}) {p : ℤ}
    {ω : AplRawCarrier K X} (hω : ω ∈ aplCompatPiece K X p) :
    aplRawDiff K X ω ∈ aplCompatPiece K X (p + 1) :=
  ⟨fun n σ ↦ (aplSimplex K n).isDG.map_mem (hω.1 n σ),
    fun _ n θ σ ↦ by
      change aplPullback K θ.toOrderHom ((aplSimplex K n).d (ω n σ)) =
        (aplSimplex K _).d (ω _ (X.map θ.op σ))
      rw [← (aplPullback K θ.toOrderHom).map_d, hω.2 θ σ]⟩

theorem aplRawDiff_mem_subalgebra (K : Type u) [CommRing K] (X : SSet.{u})
    (ω : aplFormsSubalgebra K X) :
    aplRawDiff K X ω.1 ∈ aplFormsSubalgebra K X := by
  have hle : (⨆ p : ℤ, aplCompatPiece K X p) ≤
      (⨆ q : ℤ, aplCompatPiece K X q).comap (aplRawDiff K X) :=
    iSup_le fun p _ hu ↦ Submodule.mem_iSup_of_mem (p + 1) (aplRawDiff_mem_compatPiece K X hu)
  exact hle ω.2

/-- Exterior differential $d : A_{\mathrm{PL}}(X) \to A_{\mathrm{PL}}(X)$ restricted to
`aplFormsSubalgebra K X`. -/
def aplFormsDiff (K : Type u) [CommRing K] (X : SSet.{u}) :
    aplFormsSubalgebra K X →ₗ[K] aplFormsSubalgebra K X where
  toFun ω := ⟨aplRawDiff K X ω.1, aplRawDiff_mem_subalgebra K X ω⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add (aplRawDiff K X) ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext (map_smul (aplRawDiff K X) c ω.1)

theorem aplForms_piece_neg (K : Type u) [CommRing K] (X : SSet.{u}) {p : ℤ} (hp : p < 0) :
    aplFormsPiece K X p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ω hω
  exact Subtype.ext <| funext fun n ↦ funext fun σ ↦
    eq_zero_of_mem_bot ((aplSimplex K n).piece_neg hp) (hω.1 n σ)

/-- Sullivan's cochain CDGA $A_{\mathrm{PL}}(X)$ of polynomial piecewise-linear differential forms
on a simplicial set `X : SSet.{u}`. -/
def aplForms (K : Type u) [CommRing K] (X : SSet.{u}) : CochainCDGA K where
  Carrier := aplFormsSubalgebra K X
  piece := aplFormsPiece K X
  d := aplFormsDiff K X
  isCommDG :=
    ⟨{ map_mem := fun {_ _} hω ↦ aplRawDiff_mem_compatPiece K X hω
       sq_zero := fun ω ↦ Subtype.ext <| funext fun n ↦ funext fun σ ↦
         (aplSimplex K n).isDG.sq_zero (ω.1 n σ)
       leibniz := fun {_ _} hω₁ ω₂ ↦ Subtype.ext <| funext fun n ↦ funext fun σ ↦
         (aplSimplex K n).isDG.leibniz (hω₁.1 n σ) (ω₂.1 n σ) },
     ⟨fun {_ _ _ _} hω₁ hω₂ ↦ Subtype.ext <| funext fun n ↦ funext fun σ ↦
       (aplSimplex K n).isCommDG.2.mul_comm_koszul (hω₁.1 n σ) (hω₂.1 n σ)⟩⟩
  piece_neg _ hp := aplForms_piece_neg K X hp

/-- Contravariant precomposition map `AplRawCarrier K Y →ₗ[K] AplRawCarrier K X` along a simplicial
morphism `f : X ⟶ Y`. -/
def aplRawPullLM (K : Type u) [CommRing K] {X Y : SSet.{u}} (f : X ⟶ Y) :
    AplRawCarrier K Y →ₗ[K] AplRawCarrier K X where
  toFun ω n σ := ω n (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aplRawPull_mem_compatPiece (K : Type u) [CommRing K] {X Y : SSet.{u}}
    (f : X ⟶ Y) {p : ℤ} {ω : AplRawCarrier K Y} (hω : ω ∈ aplCompatPiece K Y p) :
    aplRawPullLM K f ω ∈ aplCompatPiece K X p :=
  ⟨fun n σ ↦ hω.1 n (f.app (op ⦋n⦌) σ),
    fun m n θ σ ↦ by
      change aplPullback K θ.toOrderHom (ω n (f.app (op ⦋n⦌) σ)) =
        ω m (f.app (op ⦋m⦌) (X.map θ.op σ))
      rw [hω.2 θ (f.app (op ⦋n⦌) σ)]
      exact congrArg (ω m) (ConcreteCategory.congr_hom (f.naturality θ.op).symm σ)⟩

theorem aplRawPull_mem_subalgebra (K : Type u) [CommRing K] {X Y : SSet.{u}}
    (f : X ⟶ Y) (ω : aplFormsSubalgebra K Y) :
    aplRawPullLM K f ω.1 ∈ aplFormsSubalgebra K X := by
  have hle : (⨆ p : ℤ, aplCompatPiece K Y p) ≤
      (⨆ q : ℤ, aplCompatPiece K X q).comap (aplRawPullLM K f) :=
    iSup_le fun p _ hu ↦ Submodule.mem_iSup_of_mem p (aplRawPull_mem_compatPiece K f hu)
  exact hle ω.2

/-- Contravariant CDGA pullback $f^* : A_{\mathrm{PL}}(Y) \to A_{\mathrm{PL}}(X)$ induced by a
simplicial map `f : X ⟶ Y`. -/
def aplFormsMap (K : Type u) [CommRing K] {X Y : SSet.{u}} (f : X ⟶ Y) :
    (aplForms K Y).Hom (aplForms K X) where
  toGradedAlgHom :=
    { toAlgHom :=
        { toFun := fun ω ↦ ⟨aplRawPullLM K f ω.1, aplRawPull_mem_subalgebra K f ω⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      map_mem := fun {_ _} hω ↦ aplRawPull_mem_compatPiece K f hω }
  map_d' _ := rfl

@[simp]
theorem aplFormsMap_id (K : Type u) [CommRing K] (X : SSet.{u}) :
    aplFormsMap K (𝟙 X) = TauCeti.DGAlgHom.id (aplForms K X).isDG :=
  TauCeti.DGAlgHom.ext fun x ↦ by
    rw [TauCeti.DGAlgHom.id_apply]
    exact Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl)

theorem aplFormsMap_comp (K : Type u) [CommRing K] {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    aplFormsMap K (f ≫ g) = (aplFormsMap K f).comp (aplFormsMap K g) :=
  TauCeti.DGAlgHom.ext fun x ↦ by
    rw [TauCeti.DGAlgHom.comp_apply]
    exact Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl)

theorem aplBoundaryRestrict_mem_subalgebra (K : Type u) [CommRing K] (n : ℕ)
    (a : (aplSimplex K n).Carrier) :
    (fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
      aplPullback K (SSet.stdSimplex.asOrderHom σ.1) a) ∈
      aplFormsSubalgebra K (∂Δ[n] : SSet.{u}) := by
  change (fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
    aplPullback K (SSet.stdSimplex.asOrderHom σ.1) a) ∈
    ⨆ p : ℤ, aplCompatPiece K (∂Δ[n] : SSet.{u}) p
  induction a using DirectSum.Decomposition.inductionOn (aplSimplex K n).piece with
  | zero =>
    have h0 : (fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
        aplPullback K (SSet.stdSimplex.asOrderHom σ.1) 0) = 0 := by
      ext m σ; simp
    rw [h0]; exact zero_mem _
  | @homogeneous p u =>
    refine Submodule.mem_iSup_of_mem p ⟨fun m σ ↦ ?_, fun l m θ σ ↦ ?_⟩
    · exact (aplPullback K (SSet.stdSimplex.asOrderHom σ.1)).toGradedAlgHom.map_mem u.2
    · have hcomp : ((SSet.stdSimplex.asOrderHom σ.1) ∘ θ.toOrderHom) =
          SSet.stdSimplex.asOrderHom (((∂Δ[n] : SSet.{u}).map θ.op σ).1) := rfl
      rw [← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp, hcomp]
  | add x y hx hy =>
    have hadd : (fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
        aplPullback K (SSet.stdSimplex.asOrderHom σ.1) (x + y)) =
        (fun m σ ↦ aplPullback K (SSet.stdSimplex.asOrderHom σ.1) x) +
          (fun m σ ↦ aplPullback K (SSet.stdSimplex.asOrderHom σ.1) y) := by
      ext m σ; exact map_add _ x y
    rw [hadd]; exact add_mem hx hy

theorem aplBoundaryRestrict_map_mem (K : Type u) [CommRing K] (n : ℕ) {p : ℤ}
    {a : (aplSimplex K n).Carrier} (ha : a ∈ (aplSimplex K n).piece p) :
    (⟨fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
        aplPullback K (SSet.stdSimplex.asOrderHom σ.1) a,
      aplBoundaryRestrict_mem_subalgebra K n a⟩ :
        aplFormsSubalgebra K (∂Δ[n] : SSet.{u})) ∈
      aplFormsPiece K (∂Δ[n] : SSet.{u}) p :=
  ⟨fun m σ ↦ (aplPullback K (SSet.stdSimplex.asOrderHom σ.1)).toGradedAlgHom.map_mem ha,
   fun l m θ σ ↦ by
     change aplPullback K θ.toOrderHom (aplPullback K (SSet.stdSimplex.asOrderHom σ.1) a) =
       aplPullback K (SSet.stdSimplex.asOrderHom (((∂Δ[n] : SSet.{u}).map θ.op σ).1)) a
     have hcomp : ((SSet.stdSimplex.asOrderHom σ.1) ∘ θ.toOrderHom) =
         SSet.stdSimplex.asOrderHom (((∂Δ[n] : SSet.{u}).map θ.op σ).1) := rfl
     rw [← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp, hcomp]⟩

/-- Canonical restriction CDGA homomorphism $(A_{\mathrm{PL}})_n \to A_{\mathrm{PL}}(\partial
\Delta^n)$ pulling a form $\Omega \in (A_{\mathrm{PL}})_n$ back along every boundary simplex of
`∂Δ[n]`. -/
def aplBoundaryRestrict (K : Type u) [CommRing K] (n : ℕ) :
    (aplSimplex K n).Hom (aplForms K (∂Δ[n] : SSet.{u})) where
  toGradedAlgHom :=
    { toAlgHom :=
        { toFun := fun a ↦
            ⟨fun m (σ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ↦
              aplPullback K (SSet.stdSimplex.asOrderHom σ.1) a,
            aplBoundaryRestrict_mem_subalgebra K n a⟩
          map_one' := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ map_one _
          map_mul' := fun x y ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ map_mul _ x y
          map_zero' := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ map_zero _
          map_add' := fun x y ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ map_add _ x y
          commutes' := fun r ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦
            (aplPullback K _).toGradedAlgHom.toAlgHom.commutes r }
      map_mem := fun {_ _} ha ↦ aplBoundaryRestrict_map_mem K n ha }
  map_d' a := Subtype.ext <| funext fun _ ↦ funext fun σ ↦
    (aplPullback K (SSet.stdSimplex.asOrderHom σ.1)).map_d a

end SimplexCdga

/-! ### 3. Simplicial Boundary Extendability of $A_{\mathrm{PL},\bullet}$ -/

section Extendability

private def boundaryCodimOneFace (m : ℕ) (i : Fin (m + 2)) : (∂Δ[m + 1] : SSet.{u}) _⦋m⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i), fun hsurj ↦ by
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp at hcard⟩

private theorem aplForms_boundary_eq_of_faces {K : Type u} [CommRing K] {m : ℕ}
    {Ω : (aplSimplex K (m + 1)).Carrier} {Φ : aplFormsSubalgebra K (∂Δ[m + 1] : SSet.{u})}
    {p : ℤ} (hΦ : Φ.1 ∈ aplCompatPiece K (∂Δ[m + 1] : SSet.{u}) p)
    (hfaces : ∀ i : Fin (m + 2),
      aplPullback K (SimplexCategory.δ i).toOrderHom Ω = Φ.1 m (boundaryCodimOneFace m i)) :
    aplBoundaryRestrict K (m + 1) Ω = Φ := by
  refine Subtype.ext <| funext fun q ↦ funext fun σ ↦ ?_
  let f : ⦋q⦌ ⟶ ⦋m + 1⦌ := SSet.stdSimplex.objEquiv σ.1
  have hnot_surj : ¬ Function.Surjective f.toOrderHom := σ.2
  obtain ⟨i, g, hf_eq⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hnot_surj
  have hσ_eq : σ = (∂Δ[m + 1] : SSet.{u}).map g.op (boundaryCodimOneFace m i) := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    change f = g ≫ SimplexCategory.δ i
    exact hf_eq
  have hcompat := hΦ.2 g (boundaryCodimOneFace m i)
  rw [← hσ_eq, ← hfaces i] at hcompat
  change aplPullback K (SSet.stdSimplex.asOrderHom σ.1) Ω = Φ.1 q σ
  have hord : SSet.stdSimplex.asOrderHom σ.1 =
      (SimplexCategory.δ i).toOrderHom ∘ g.toOrderHom := by
    funext x
    change f.toOrderHom x = (g ≫ SimplexCategory.δ i).toOrderHom x
    rw [hf_eq]
  rw [hord, aplPullback_comp, TauCeti.DGAlgHom.comp_apply, hcompat]

private theorem aplFaceCompat {K : Type u} [CommRing K] {m : ℕ}
    {Φ : aplFormsSubalgebra K (∂Δ[m + 2] : SSet.{u})} {p : ℤ}
    (hΦ : Φ.1 ∈ aplCompatPiece K (∂Δ[m + 2] : SSet.{u}) p)
    {i j : Fin (m + 2)} (hij : i ≤ j) :
    aplPullback K (SimplexCategory.δ i).toOrderHom
      (Φ.1 (m + 1) (boundaryCodimOneFace (m + 1) j.succ)) =
    aplPullback K (SimplexCategory.δ j).toOrderHom
      (Φ.1 (m + 1) (boundaryCodimOneFace (m + 1) i.castSucc)) := by
  rw [hΦ.2 (SimplexCategory.δ i) (boundaryCodimOneFace (m + 1) j.succ),
    hΦ.2 (SimplexCategory.δ j) (boundaryCodimOneFace (m + 1) i.castSucc)]
  refine congrArg (Φ.1 m) ?_
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  exact SimplexCategory.δ_comp_δ hij

/-- **Extendability of Simplicial Polynomial Differential Forms** (Sullivan, 1977;
Félix–Halperin–Thomas, *Rational Homotopy Theory*, GTM 205, Lemma 10.7): for every $n \ge 0$ and
every cohomological degree $p \in \mathbb{Z}$, the boundary restriction homomorphism
`aplBoundaryRestrict K n` maps `(aplSimplex K n).piece p` surjectively onto
`(aplForms K ∂Δ[n]).piece p`. -/
theorem aplSimplex_isExtendable (K : Type u) [CommRing K] (n : ℕ) (p : ℤ) :
    Function.Surjective (fun ω : (aplSimplex K n).piece p ↦
      (⟨aplBoundaryRestrict K n ω.1,
        (aplBoundaryRestrict K n).toGradedAlgHom.map_mem ω.2⟩ :
          (aplForms K (∂Δ[n] : SSet.{u})).piece p)) := by
  intro Φ
  rcases n with _ | m
  · refine ⟨0, Subtype.ext <| Subtype.ext <| funext fun q ↦ funext fun σ ↦ ?_⟩
    exact False.elim (σ.2 fun y ↦ ⟨0, Fin.ext (by omega)⟩)
  · rcases m with _ | d
    · -- Case n = 1 (Δ¹ with 2 vertex faces δ 0 and δ 1):
      let Φ_sub : aplFormsSubalgebra K (∂Δ[1] : SSet.{u}) := Φ.1
      have hΦ_compat : Φ_sub.1 ∈ aplCompatPiece K (∂Δ[1] : SSet.{u}) p := Φ.2
      let ω₀ := Φ_sub.1 0 (boundaryCodimOneFace 0 0)
      let ω₁ := Φ_sub.1 0 (boundaryCodimOneFace 0 1)
      have hω₀_mem : ω₀ ∈ (aplSimplex K 0).piece p := hΦ_compat.1 0 _
      have hω₁_mem : ω₁ ∈ (aplSimplex K 0).piece p := hΦ_compat.1 0 _
      rcases eq_or_ne p 0 with rfl | hp0
      · have hzero_piece : ∀ z ∈ (aplSimplex K 0).piece 0,
            ∃ c : K, z = algebraMap K (aplSimplex K 0).Carrier c := fun z hz ↦
          TauCeti.SignedSym.homogeneous_induction (aplCoordGrading K 0)
            (P := fun _ x ↦ ∃ c : K,
              x = algebraMap K (TauCeti.SignedSym (aplCoordGrading K 0)) c)
            ⟨1, (map_one _).symm⟩
            (fun _ x _ ↦ ⟨0, by
              have hx0 : x = 0 := Subsingleton.elim x 0
              rw [hx0, map_zero, map_zero]⟩)
            (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ * c₂, by rw [hc₁, hc₂, ← map_mul]⟩)
            (fun _ ↦ ⟨0, (map_zero _).symm⟩)
            (fun _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [hc₁, hc₂, ← map_add]⟩)
            (fun _ r _ ⟨c, hc⟩ ↦ ⟨r * c, by rw [hc, Algebra.smul_def, ← map_mul]⟩)
            hz
        obtain ⟨c₀, hc₀⟩ := hzero_piece ω₀ hω₀_mem
        obtain ⟨c₁, hc₁⟩ := hzero_piece ω₁ hω₁_mem
        let Ω : (aplSimplex K 1).Carrier :=
          c₁ • baryCoord K 1 0 + c₀ • baryCoord K 1 1
        have hΩ_mem : Ω ∈ (aplSimplex K 1).piece 0 :=
          add_mem (Submodule.smul_mem _ c₁ (baryCoord_mem K 1 0))
            (Submodule.smul_mem _ c₀ (baryCoord_mem K 1 1))
        refine ⟨⟨Ω, hΩ_mem⟩, Subtype.ext ?_⟩
        refine aplForms_boundary_eq_of_faces hΦ_compat fun i ↦ ?_
        have hb0 : baryCoord K 0 0 = 1 := by
          have h := sum_baryCoord_eq_one K 0
          rwa [Fin.sum_univ_one] at h
        have hδ0_zero : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 := rfl
        have hδ1_zero : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := rfl
        fin_cases i
        · dsimp only [Ω]
          rw [map_add, map_smul, map_smul, aplPullback_baryCoord, aplPullback_baryCoord]
          change c₁ • baryPullSum K (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 +
            c₀ • baryPullSum K (SimplexCategory.δ (0 : Fin 2)).toOrderHom 1 = ω₀
          have hs0 : baryPullSum K (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 0 := by
            rw [baryPullSum, Fin.sum_univ_one, hδ0_zero]; simp
          have hs1 : baryPullSum K (SimplexCategory.δ (0 : Fin 2)).toOrderHom 1 = 1 := by
            rw [baryPullSum, Fin.sum_univ_one, hδ0_zero]; simp [hb0]
          rw [hs0, hs1, smul_zero, zero_add, ← Algebra.algebraMap_eq_smul_one, ← hc₀]
        · dsimp only [Ω]
          rw [map_add, map_smul, map_smul, aplPullback_baryCoord, aplPullback_baryCoord]
          change c₁ • baryPullSum K (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 +
            c₀ • baryPullSum K (SimplexCategory.δ (1 : Fin 2)).toOrderHom 1 = ω₁
          have hs0 : baryPullSum K (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 1 := by
            rw [baryPullSum, Fin.sum_univ_one, hδ1_zero]; simp [hb0]
          have hs1 : baryPullSum K (SimplexCategory.δ (1 : Fin 2)).toOrderHom 1 = 0 := by
            rw [baryPullSum, Fin.sum_univ_one, hδ1_zero]; simp
          rw [hs0, hs1, smul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one, ← hc₁]
      · have hzero_bot : (aplSimplex K 0).piece p = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro z hz
          refine TauCeti.SignedSym.homogeneous_induction (aplCoordGrading K 0)
            (P := fun q x ↦ q ≠ 0 → x = 0)
            (fun h ↦ absurd rfl h)
            (fun _ x _ _ ↦ by
              have hx0 : x = 0 := Subsingleton.elim x 0
              rw [hx0, map_zero])
            (fun q _ x y hx hy hqr ↦ by
              by_cases hq : q = 0
              · rw [hy (by omega), mul_zero]
              · rw [hx hq, zero_mul])
            (fun _ _ ↦ rfl)
            (fun _ _ _ hx hy hq ↦ by rw [hx hq, hy hq, add_zero])
            (fun _ c _ hx hq ↦ by rw [hx hq, smul_zero])
            hz hp0
        refine ⟨0, Subtype.ext ?_⟩
        refine aplForms_boundary_eq_of_faces hΦ_compat fun i ↦ ?_
        rw [ZeroMemClass.coe_zero, map_zero,
          eq_zero_of_mem_bot hzero_bot (hΦ_compat.1 0 (boundaryCodimOneFace 0 i))]
    · -- Case n = d + 2 ≥ 2 (m = d + 1 ≥ 1):
      let Φ_sub : aplFormsSubalgebra K (∂Δ[d + 2] : SSet.{u}) := Φ.1
      have hΦ_compat : Φ_sub.1 ∈ aplCompatPiece K (∂Δ[d + 2] : SSet.{u}) p := Φ.2
      let ω : Fin (d + 3) → (aplSimplex K (d + 1)).Carrier :=
        fun i ↦ Φ_sub.1 (d + 1) (boundaryCodimOneFace (d + 1) i)
      have hω_mem : ∀ i : Fin (d + 3), ω i ∈ (aplSimplex K (d + 1)).piece p :=
        fun i ↦ hΦ_compat.1 (d + 1) _
      -- Step A: match faces 0, ..., d + 1 via degeneracies σ k (0 ≤ k ≤ d + 1):
      have hstepA : ∀ (k : ℕ) (hk : k ≤ d + 2),
          ∃ Ω_k ∈ (aplSimplex K (d + 2)).piece p,
            ∀ (a : ℕ) (ha : a < k),
              aplPullback K
                (SimplexCategory.δ (⟨a, by omega⟩ : Fin (d + 3))).toOrderHom Ω_k =
                ω ⟨a, by omega⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨0, zero_mem _, fun _ ha ↦ absurd ha (Nat.not_lt_zero _)⟩
        | succ k ih =>
          intro hk
          obtain ⟨Ω_k, hΩ_mem, hΩ_prev⟩ := ih (by omega)
          let kFin : Fin (d + 2) := ⟨k, by omega⟩
          let η_k : (aplSimplex K (d + 1)).Carrier :=
            ω kFin.castSucc -
              aplPullback K (SimplexCategory.δ kFin.castSucc).toOrderHom Ω_k
          have hη_mem : η_k ∈ (aplSimplex K (d + 1)).piece p :=
            sub_mem (hω_mem _) ((aplPullback K _).toGradedAlgHom.map_mem hΩ_mem)
          let Ω_next : (aplSimplex K (d + 2)).Carrier :=
            Ω_k + aplPullback K (SimplexCategory.σ kFin).toOrderHom η_k
          refine ⟨Ω_next,
            add_mem hΩ_mem ((aplPullback K _).toGradedAlgHom.map_mem hη_mem),
            fun a ha ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha_lt | ha_eq
          · have hk_pos : 1 ≤ k := by omega
            let i₀ : Fin (d + 2) := ⟨a, by omega⟩
            let j₀ : Fin (d + 2) := ⟨k - 1, by omega⟩
            let j' : Fin (d + 1) := ⟨k - 1, by omega⟩
            have hij₀ : i₀ ≤ j₀ := by change a ≤ k - 1; omega
            have hij' : i₀ ≤ j'.castSucc := by change a ≤ k - 1; omega
            have hj_succ : j₀.succ = kFin.castSucc := by ext; simp [j₀, kFin]; omega
            have hi_cast : i₀.castSucc = (⟨a, by omega⟩ : Fin (d + 3)) := rfl
            have hη_vanish : aplPullback K (SimplexCategory.δ i₀).toOrderHom η_k = 0 := by
              dsimp only [η_k]
              rw [map_sub, ← hj_succ, aplFaceCompat hΦ_compat hij₀,
                ← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp]
              have hcomm_δ : ((SimplexCategory.δ j₀.succ).toOrderHom ∘
                  (SimplexCategory.δ i₀).toOrderHom) =
                  ((SimplexCategory.δ i₀.castSucc).toOrderHom ∘
                    (SimplexCategory.δ j₀).toOrderHom) := by
                funext x
                exact congrArg (fun f : ⦋d⦌ ⟶ ⦋d + 2⦌ ↦ f.toOrderHom x)
                  (SimplexCategory.δ_comp_δ hij₀)
              rw [hcomm_δ, aplPullback_comp, TauCeti.DGAlgHom.comp_apply, hi_cast,
                hΩ_prev a ha_lt, sub_self]
            dsimp only [Ω_next]
            rw [map_add, hΩ_prev a ha_lt, ← hi_cast, ← TauCeti.DGAlgHom.comp_apply,
              ← aplPullback_comp]
            have hcosimp : ((SimplexCategory.σ kFin).toOrderHom ∘
                (SimplexCategory.δ i₀.castSucc).toOrderHom) =
                ((SimplexCategory.δ i₀).toOrderHom ∘
                  (SimplexCategory.σ j').toOrderHom) := by
              have h_eq : kFin = j'.succ := by ext; simp [kFin, j']; omega
              rw [h_eq]
              funext x
              exact congrArg (fun f : ⦋d + 1⦌ ⟶ ⦋d + 1⦌ ↦ f.toOrderHom x)
                (SimplexCategory.δ_comp_σ_of_le hij')
            rw [hcosimp, aplPullback_comp, TauCeti.DGAlgHom.comp_apply, hη_vanish, map_zero,
              add_zero]
          · subst ha_eq
            dsimp only [Ω_next]
            have hk_cast : (⟨a, by omega⟩ : Fin (d + 3)) = kFin.castSucc := rfl
            rw [hk_cast, map_add, ← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp]
            have hself : ((SimplexCategory.σ kFin).toOrderHom ∘
                (SimplexCategory.δ kFin.castSucc).toOrderHom) = id := by
              funext x
              exact congrArg (fun f : ⦋d + 1⦌ ⟶ ⦋d + 1⦌ ↦ f.toOrderHom x)
                (SimplexCategory.δ_comp_σ_self (i := kFin))
            rw [hself, aplPullback_id, TauCeti.DGAlgHom.id_apply]
            dsimp only [η_k]
            abel
      obtain ⟨Ω₀, hΩ₀_mem, hΩ₀_faces⟩ := hstepA (d + 2) le_rfl
      -- Step B: match the final face Fin.last (d + 2) via barycentric Fin.lastCases average:
      let η : (aplSimplex K (d + 1)).Carrier :=
        ω (Fin.last (d + 2)) -
          aplPullback K (SimplexCategory.δ (Fin.last (d + 2))).toOrderHom Ω₀
      have hη_mem : η ∈ (aplSimplex K (d + 1)).piece p :=
        sub_mem (hω_mem _) ((aplPullback K _).toGradedAlgHom.map_mem hΩ₀_mem)
      have hη_faces : ∀ r : Fin (d + 2),
          aplPullback K (SimplexCategory.δ r).toOrderHom η = 0 := fun r ↦ by
        dsimp only [η]
        have hlast_eq : Fin.last (d + 2) = (Fin.last (d + 1)).succ := by ext; simp
        rw [map_sub, hlast_eq, aplFaceCompat hΦ_compat (Fin.le_last r),
          ← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp]
        have hcomm_δ : ((SimplexCategory.δ (Fin.last (d + 1)).succ).toOrderHom ∘
            (SimplexCategory.δ r).toOrderHom) =
            ((SimplexCategory.δ r.castSucc).toOrderHom ∘
              (SimplexCategory.δ (Fin.last (d + 1))).toOrderHom) := by
          funext x
          exact congrArg (fun f : ⦋d⦌ ⟶ ⦋d + 2⦌ ↦ f.toOrderHom x)
            (SimplexCategory.δ_comp_δ (Fin.le_last r))
        rw [hcomm_δ, aplPullback_comp, TauCeti.DGAlgHom.comp_apply]
        have hr_prev := hΩ₀_faces r.1 r.2
        have hr_cast : (⟨r.1, by omega⟩ : Fin (d + 3)) = r.castSucc := rfl
        rw [hr_cast] at hr_prev
        rw [hr_prev, sub_self]
      let psiMap : Fin (d + 2) → Fin (d + 3) → Fin (d + 2) :=
        fun q ↦ Fin.lastCases q id
      let Ω_lift : (aplSimplex K (d + 2)).Carrier :=
        ∑ q : Fin (d + 2),
          baryCoord K (d + 2) q.castSucc * aplPullback K (psiMap q) η
      have hΩ_lift_mem : Ω_lift ∈ (aplSimplex K (d + 2)).piece p := by
        refine Submodule.sum_mem _ fun q _ ↦ ?_
        have h0p : (0 : ℤ) + p = p := zero_add p
        exact h0p ▸ SetLike.mul_mem_graded (baryCoord_mem K (d + 2) q.castSucc)
          ((aplPullback K (psiMap q)).toGradedAlgHom.map_mem hη_mem)
      refine ⟨⟨Ω₀ + Ω_lift, add_mem hΩ₀_mem hΩ_lift_mem⟩, Subtype.ext ?_⟩
      refine aplForms_boundary_eq_of_faces hΦ_compat fun i ↦ ?_
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · -- Last face i = Fin.last (d + 2):
        rw [map_add]
        have hδ_last : (SimplexCategory.δ (Fin.last (d + 2))).toOrderHom =
            (Fin.castSucc : Fin (d + 2) → Fin (d + 3)) := by
          funext x; simp [SimplexCategory.δ, Fin.succAbove_last]
        have hlift_last :
            aplPullback K (SimplexCategory.δ (Fin.last (d + 2))).toOrderHom Ω_lift = η := by
          dsimp only [Ω_lift]
          rw [map_sum]
          have hterm : ∀ q : Fin (d + 2),
              aplPullback K (SimplexCategory.δ (Fin.last (d + 2))).toOrderHom
                (baryCoord K (d + 2) q.castSucc * aplPullback K (psiMap q) η) =
                baryCoord K (d + 1) q * η := fun q ↦ by
            rw [map_mul, aplPullback_baryCoord, ← TauCeti.DGAlgHom.comp_apply,
              ← aplPullback_comp, hδ_last]
            have hpsi_comp : psiMap q ∘ Fin.castSucc = id := by
              funext x; dsimp only [Function.comp_apply, psiMap]; rw [Fin.lastCases_castSucc]
            have hb_pull : baryPullSum K (Fin.castSucc : Fin (d + 2) → Fin (d + 3)) q.castSucc =
                baryCoord K (d + 1) q := by
              dsimp only [baryPullSum]
              rw [Finset.sum_eq_single q]
              · simp
              · intro x _ hxq
                have hne : x.castSucc ≠ q.castSucc :=
                  fun h ↦ hxq (Fin.castSucc_injective _ h)
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ q) hnot
            rw [hb_pull, hpsi_comp, aplPullback_id, TauCeti.DGAlgHom.id_apply]
          simp_rw [hterm, ← Finset.sum_mul, sum_baryCoord_eq_one, one_mul]
        rw [hlift_last]; dsimp only [η]; abel
      · -- Earlier faces i = r.castSucc (r : Fin (d + 2)):
        rw [map_add]
        have hr_prev := hΩ₀_faces r.1 r.2
        have hr_cast : (⟨r.1, by omega⟩ : Fin (d + 3)) = r.castSucc := rfl
        rw [hr_cast] at hr_prev
        rw [hr_prev]
        suffices aplPullback K (SimplexCategory.δ r.castSucc).toOrderHom Ω_lift = 0 by
          rw [this, add_zero]
        dsimp only [Ω_lift]
        rw [map_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [map_mul]
        by_cases hqr : q = r
        · subst hqr
          have hb0 : aplPullback K (SimplexCategory.δ q.castSucc).toOrderHom
              (baryCoord K (d + 2) q.castSucc) = 0 := by
            rw [aplPullback_baryCoord]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            have hne : (SimplexCategory.δ q.castSucc).toOrderHom x ≠ q.castSucc :=
              Fin.succAbove_ne q.castSucc x
            simp [hne]
          rw [hb0, zero_mul]
        · obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hqr
          let tauMap : Fin (d + 2) → Fin (d + 1) := Fin.lastCases q' id
          have hfact : psiMap q ∘ (SimplexCategory.δ r.castSucc).toOrderHom =
              (SimplexCategory.δ r).toOrderHom ∘ tauMap := by
            funext (x : Fin (d + 2))
            refine Fin.lastCases ?_ (fun y ↦ ?_) x
            · change psiMap q (r.castSucc.succAbove (Fin.last (d + 1))) =
                r.succAbove (tauMap (Fin.last (d + 1)))
              have hlast_succ : r.castSucc.succAbove (Fin.last (d + 1)) = Fin.last (d + 2) := by
                rw [Fin.succAbove_of_le_castSucc]
                · rfl
                · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r)
              rw [hlast_succ]
              dsimp only [psiMap, tauMap]
              rw [Fin.lastCases_last, Fin.lastCases_last, hq']
            · change psiMap q (r.castSucc.succAbove y.castSucc) =
                r.succAbove (tauMap y.castSucc)
              have hcast_succ : r.castSucc.succAbove y.castSucc = (r.succAbove y).castSucc := by
                apply Fin.ext
                simp only [Fin.succAbove]
                split_ifs with h1 h2 <;> simp_all [Fin.lt_def]; omega
              rw [hcast_succ]
              dsimp only [psiMap, tauMap]
              rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; rfl
          rw [← TauCeti.DGAlgHom.comp_apply, ← aplPullback_comp, hfact, aplPullback_comp,
            TauCeti.DGAlgHom.comp_apply, hη_faces r, map_zero, mul_zero]

end Extendability

end RationalHomotopy
