module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveTrace
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Projective Serre Duality for Coherent Sheaves on `ℙ^{n+1}_k`

This module proves Hartshorne Theorem III.7.1: for `P = Proj (Sym_k (Fin (n + 2) → k))`
(`ℙ^{n+1}_k`), every coherent `𝒪_P`-module `F`, and every `q ≤ n + 1`, the Yoneda pairing
`projSerreDualityExtEquiv` gives a `k`-linear isomorphism
`Ext^{n+1-q}_P(F, 𝒪(-(n+2))) ≃ₗ[k] Module.Dual k (Ext^q_P(𝒪_P, F))`.

Building on `ProjectiveTrace`, the proof proceeds in four stages:
1. Natural Yoneda pairing `projYonedaPairing` and strict long-exact-sequence compatibility.
2. Bijectivity on twisting sheaves `𝒪(m)` (degree `n + 1` via trace non-degeneracy and
   `pTwistExtFacts`, degree `0` via the monoidal transpose trick, intermediate degrees by
   vanishing) and finite direct sums `𝒪(m)^r`.
3. Elementary Serre's Theorem A: every coherent `𝒪_P`-module admits an epimorphism from
   some `𝒪(-K)^r`.
4. Descending induction on `q` from `n + 1` down to `0` via the four-lemmas.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace
open MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.SerreDualityProof ZeroObject

universe u

namespace AlgebraicGeometry.SerreDualityProof

section ProjectiveExtDuality

variable (k : Type u) [Field k] (n : ℕ)

/-! ### 1. Natural Yoneda Pairing & Exactness Compatibility -/

/-- `k`-linear equivalence `Ext^r(X, Y) ≃ₗ[k] Ext^r(𝒪(m) ⊗ X, 𝒪(m) ⊗ Y)`. -/
private def twistExtLinearEquiv (m : ℤ)
    (X Y : (projScheme k n).Modules) (r : ℕ) :
    Ext.{u} X Y r ≃ₗ[k]
      Ext.{u} ((MonoidalCategory.tensorLeft (pTwist k n m)).obj X)
        ((MonoidalCategory.tensorLeft (pTwist k n m)).obj Y) r :=
  tensorLeftExtLinearEquivScheme (k := k) (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m) X Y r

private lemma twistExtLinearEquiv_apply (m : ℤ)
    (X Y : (projScheme k n).Modules) (r : ℕ) (α : Ext.{u} X Y r) :
    twistExtLinearEquiv k n m X Y r α =
      α.mapExactFunctor (MonoidalCategory.tensorLeft (pTwist k n m)) :=
  tensorLeftExtLinearEquivScheme_apply (k := k) (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m) X Y r α

/-- `k`-linear isomorphism `Ext^r(𝒪(m), 𝒪(m')) ≃ₗ[k] Ext^r(𝒪, 𝒪(m' - m))`. -/
private def extTwistingLinearEquiv (m m' : ℤ) (r : ℕ) :
    Ext.{u} (pTwist k n m) (pTwist k n m') r ≃ₗ[k]
      Ext.{u} (structureModule (projScheme k n)) (pTwist k n (m' - m)) r :=
  let e1 := twistExtLinearEquiv k n (-m) (pTwist k n m) (pTwist k n m') r
  let isoL : (MonoidalCategory.tensorLeft (pTwist k n (-m))).obj (pTwist k n m) ≅
      structureModule (projScheme k n) :=
    twistTensorIso k n (-m) m ≪≫
      eqToIso (congrArg (pTwist k n) (neg_add_cancel m)) ≪≫
      (unitIsoTwistingZero k n).symm
  let isoR : (MonoidalCategory.tensorLeft (pTwist k n (-m))).obj (pTwist k n m') ≅
      pTwist k n (m' - m) :=
    twistTensorIso k n (-m) m' ≪≫
      eqToIso (congrArg (pTwist k n) (neg_add_eq_sub m m'))
  e1.trans (TauCeti.extLinearEquivOfIso k isoL isoR r)

/-- Postcomposition on `Ext^q(𝒪_P, -)` induced by `f : F ⟶ G`. -/
private def extPostcomp {F G : (projScheme k n).Modules} (f : F ⟶ G) (q : ℕ) :
    Ext.{u} (structureModule (projScheme k n)) F q →ₗ[k]
      Ext.{u} (structureModule (projScheme k n)) G q where
  toFun x := x.comp (Ext.mk₀ f) (add_zero q)
  map_add' x y := Ext.add_comp _ _ _ _
  map_smul' c x := by rw [Ext.smul_comp, RingHom.id_apply]

private lemma extPostcomp_apply {F G : (projScheme k n).Modules} (f : F ⟶ G) (q : ℕ)
    (x : Ext.{u} (structureModule (projScheme k n)) F q) :
    extPostcomp k n f q x = x.comp (Ext.mk₀ f) (add_zero q) :=
  rfl

/-- The Yoneda pairing
`Ext^{n+1-q}_P(F, 𝒪(-(n+2))) →ₗ[k] Module.Dual k (Ext^q(𝒪_P, F))`. -/
private def projYonedaPairing (F : (projScheme k n).Modules) (q : ℕ) (hq : q ≤ n + 1) :
    Ext.{u} F (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q) →ₗ[k]
      Module.Dual k (Ext.{u} (structureModule (projScheme k n)) F q) where
  toFun α :=
    { toFun := fun x ↦ projTopTraceExt k n (x.comp α (Nat.add_sub_of_le hq))
      map_add' := fun x y ↦ by rw [Ext.add_comp, map_add]
      map_smul' := fun c x ↦ by rw [Ext.smul_comp, map_smul, RingHom.id_apply] }
  map_add' α β := by
    ext x
    change projTopTraceExt k n (x.comp (α + β) (Nat.add_sub_of_le hq)) = _
    rw [Ext.comp_add, map_add]; rfl
  map_smul' c α := by
    ext x
    change projTopTraceExt k n (x.comp (c • α) (Nat.add_sub_of_le hq)) = _
    rw [Ext.comp_smul, map_smul, RingHom.id_apply]; rfl

private lemma projYonedaPairing_apply (F : (projScheme k n).Modules) (q : ℕ)
    (hq : q ≤ n + 1)
    (α : Ext.{u} F (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q))
    (x : Ext.{u} (structureModule (projScheme k n)) F q) :
    projYonedaPairing k n F q hq α x =
      projTopTraceExt k n (x.comp α (Nat.add_sub_of_le hq)) :=
  rfl

/-- Precomposition with `f : F ⟶ G` matches the dual of `extPostcomp f` under
`projYonedaPairing`. -/
private lemma projYonedaPairing_precomp {F G : (projScheme k n).Modules} (f : F ⟶ G)
    (q : ℕ) (hq : q ≤ n + 1)
    (α : Ext.{u} G (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q)) :
    projYonedaPairing k n F q hq ((Ext.mk₀ f).comp α (zero_add (n + 1 - q))) =
      (extPostcomp k n f q).dualMap (projYonedaPairing k n G q hq α) := by
  ext x
  rw [projYonedaPairing_apply, LinearMap.dualMap_apply, projYonedaPairing_apply, extPostcomp_apply]
  congr 1
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ (Nat.add_sub_of_le hq)).symm

/-- For a short exact sequence `S`, the covariant connecting homomorphism on `Ext(𝒪_P, -)` is
postcomposition with `hS.extClass`. -/
private def extConnecting {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Ext.{u} (structureModule (projScheme k n)) S.X₃ q →ₗ[k]
      Ext.{u} (structureModule (projScheme k n)) S.X₁ (q + 1) where
  toFun x := x.comp hS.extClass rfl
  map_add' x y := Ext.add_comp _ _ _ _
  map_smul' c x := by rw [Ext.smul_comp, RingHom.id_apply]

/-- Strict compatibility of `projYonedaPairing` with the connecting homomorphisms (zero sign!). -/
private lemma projYonedaPairing_connecting {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (q : ℕ) (hq : q < n + 1)
    (α : Ext.{u} S.X₁ (pTwist k n (-(n + 2 : ℤ))) (n + 1 - (q + 1))) :
    projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq)
        (hS.extClass.comp α (by omega : 1 + (n + 1 - (q + 1)) = n + 1 - q)) =
      (extConnecting k n hS q).dualMap (projYonedaPairing k n S.X₁ (q + 1) hq α) := by
  ext x
  rw [projYonedaPairing_apply, LinearMap.dualMap_apply, projYonedaPairing_apply]
  dsimp only [extConnecting, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact (Ext.comp_assoc _ _ _ rfl (by omega) (by omega)).symm

private lemma ext_precomp_linear_exact₁ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (Y : (projScheme k n).Modules) (r r' : ℕ) (hrr : 1 + r = r') :
    Function.Exact
      (Ext.bilinearCompOfLinear k S.X₁ S.X₂ Y 0 r r (zero_add r) (Ext.mk₀ S.f))
      (Ext.bilinearCompOfLinear k S.X₃ S.X₁ Y 1 r r' hrr hS.extClass) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₁ hS Y x hrr hx
  · rintro ⟨y, rfl⟩
    change hS.extClass.comp ((Ext.mk₀ S.f).comp y (zero_add r)) hrr = 0
    rw [← Ext.comp_assoc_of_second_deg_zero hS.extClass (Ext.mk₀ S.f) y hrr,
      ShortComplex.ShortExact.extClass_comp, Ext.zero_comp]

private lemma ext_precomp_linear_exact₂ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (Y : (projScheme k n).Modules) (r : ℕ) :
    Function.Exact
      (Ext.bilinearCompOfLinear k S.X₂ S.X₃ Y 0 r r (zero_add r) (Ext.mk₀ S.g))
      (Ext.bilinearCompOfLinear k S.X₁ S.X₂ Y 0 r r (zero_add r) (Ext.mk₀ S.f)) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₂ hS Y x hx
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp y (zero_add r)) (zero_add r) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ S.f) (Ext.mk₀ S.g) y (zero_add r),
      Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp]

private lemma ext_precomp_linear_exact₃ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (Y : (projScheme k n).Modules) (r r' : ℕ) (hrr : 1 + r = r') :
    Function.Exact
      (Ext.bilinearCompOfLinear k S.X₃ S.X₁ Y 1 r r' hrr hS.extClass)
      (Ext.bilinearCompOfLinear k S.X₂ S.X₃ Y 0 r' r' (zero_add r') (Ext.mk₀ S.g)) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₃ hS Y x hx hrr
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.g).comp (hS.extClass.comp y hrr) (zero_add r') = 0
    rw [← Ext.comp_assoc (Ext.mk₀ S.g) hS.extClass y (zero_add 1) hrr (by omega),
      ShortComplex.ShortExact.comp_extClass, Ext.zero_comp]

private lemma ext_covariant_exact₁ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extConnecting k n hS q) (extPostcomp k n S.f (q + 1)) := by
  intro x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₁ (structureModule _) hS x hx rfl
  · rintro ⟨y, rfl⟩
    change (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero _ hS.extClass (Ext.mk₀ S.f) rfl,
      ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

private lemma ext_covariant_exact₂ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extPostcomp k n S.f q) (extPostcomp k n S.g q) := by
  intro x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₂ (structureModule _) hS x hx
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.f) (add_zero q)).comp (Ext.mk₀ S.g) (add_zero q) = 0
    rw [Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ S.f) (Ext.mk₀ S.g) (add_zero q),
      Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]

private lemma ext_covariant_exact₃ {S : ShortComplex (projScheme k n).Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extPostcomp k n S.g q) (extConnecting k n hS q) := by
  intro x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₃ (structureModule _) hS x rfl hx
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.g) (add_zero q)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ S.g) hS.extClass rfl,
      ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-! ### 2. Base Cases: Twisting Sheaves `𝒪(m)` and Finite Direct Sums `𝒪(m)^r` -/

private lemma twistingSheaf_eqToHom_app_apply {a b : ℤ} (hab : a = b)
    (U : (Proj (projGrading k n)).Opens)
    (z : Γ(Proj.twistingSheaf (projGrading k n) a, U)) (x : U) :
    ((eqToHom (congrArg (Proj.twistingSheaf (projGrading k n)) hab)).app U z).1 x = z.1 x := by
  subst hab
  rfl

private lemma exists_top_section_nonzero_trace (m : ℤ) (hm : m ≤ -(n + 2 : ℤ))
    (f : pTwist k n m ⟶ pTwist k n (-(n + 2 : ℤ))) (hfne : f ≠ 0) :
    ∃ xExt : Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) (n + 1),
      projTopTraceExt k n (xExt.comp (Ext.mk₀ f) (add_zero (n + 1))) ≠ 0 := by
  let fProj : Proj.twistingSheaf (projGrading k n) m ⟶
      Proj.twistingSheaf (projGrading k n) (-(n + 2 : ℤ)) :=
    homOfEqHEq (projScheme_eq k n).symm (pTwist_heq k n m).symm
      (pTwist_heq k n (-(n + 2 : ℤ))).symm f
  have hfProj_ne : fProj ≠ 0 := fun h0 ↦ hfne <| by
    apply (homOfEqHEq_bijective (projScheme_eq k n).symm (pTwist_heq k n m).symm
      (pTwist_heq k n (-(n + 2 : ℤ))).symm).1
    rw [homOfEqHEq_zero]
    exact h0
  set d : ℕ := (-(n + 2 : ℤ) - m).toNat
  have hd : m + (d : ℤ) = -(n + 2 : ℤ) := by
    dsimp [d]
    omega
  let f' : Proj.twistingSheaf (projGrading k n) m ⟶
      Proj.twistingSheaf (projGrading k n) (m + d) :=
    fProj ≫ eqToHom (congrArg (Proj.twistingSheaf (projGrading k n)) hd.symm)
  obtain ⟨h, hh⟩ := twistingMulHom_surjective k n m d f'
  have hhne : h.1 ≠ 0 := by
    intro h0
    apply hfProj_ne
    have hsub0 : h = 0 := Subtype.ext h0
    rw [hsub0, twistingMulHom_zero] at hh
    have : f' = 0 := hh.symm
    calc fProj = f' ≫ eqToHom (congrArg (Proj.twistingSheaf (projGrading k n)) hd) := by
          simp [f']
      _ = 0 := by rw [this, Limits.zero_comp]
  let eP := SymmetricAlgebra.equivMvPolynomial (projBasis k n)
  have hePne : eP h.1 ≠ 0 := fun h0 ↦ hhne (eP.injective (h0.trans (map_zero eP).symm))
  have hsupp : (eP h.1).support.Nonempty := MvPolynomial.support_nonempty.mpr hePne
  obtain ⟨a, ha⟩ := hsupp
  have ha_ne : (eP h.1).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  have ha_deg : a.degree = d := by
    have hhom := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k
      (Fin (n + 2) → k) (projBasis k n) d h.1).mpr h.2
    exact (MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hhom ha).symm
  let K : ℕ := Finset.univ.sup a + 1
  have ha_le : a ≤ (K - 1) • onesExp n := by
    intro i
    simp only [Finsupp.smul_apply, smul_eq_mul, onesExp_apply, mul_one]
    have := Finset.le_sup (f := a) (Finset.mem_univ i)
    omega
  let qExp : Fin (n + 2) →₀ ℕ := (K - 1) • onesExp n - a
  have hqAdd : qExp + a = (K - 1) • onesExp n := tsub_add_cancel_of_le ha_le
  have hqDeg : qExp.degree + d = (K - 1) * (n + 2) := by
    have h1 : (qExp + a).degree = qExp.degree + a.degree := by
      change (qExp + a).sum (fun _ v ↦ v) = qExp.sum (fun _ v ↦ v) + a.sum (fun _ v ↦ v)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have h2 : ((K - 1) • onesExp n).degree = (K - 1) * (n + 2) := by
      change ((K - 1) • onesExp n).sum (fun _ v ↦ v) = (K - 1) * (n + 2)
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [mul_comm]
    rw [← ha_deg, ← h1, hqAdd, h2]
  have hKmul : K * (n + 2) = (K - 1) * (n + 2) + (n + 2) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.succ_pos _)]
  let q : SymmetricAlgebra k (Fin (n + 2) → k) := (projBasis k n).symmetricAlgebra qExp
  have hqMem : q ∈ projGrading k n qExp.degree :=
    (projBasis k n).symmetricAlgebra_mem_homogeneousSubmodule qExp
  let s : Γ(Proj.twistingSheaf (projGrading k n) m,
      Proj.basicOpen (projGrading k n) (prodCoord k n)) :=
    Proj.twistingSheaf.const (i := K * (n + 2)) (j := qExp.degree) (by omega)
      q (prodCoord k n ^ K) hqMem
      (by simpa [mul_comm] using SetLike.pow_mem_graded K (prodCoord_mem k n))
      (Proj.basicOpen (projGrading k n) (prodCoord k n))
      (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem K hmem))
  refine ⟨fromTopOpenToPTwistExt k n m s, ?_⟩
  rw [projTopTraceExt_comp_fromTopOpen]
  have hfs : fProj.app (Proj.basicOpen (projGrading k n) (prodCoord k n)) s =
      Proj.twistingSheaf.const (i := K * (n + 2)) (j := qExp.degree + d) (by omega)
        (q * h.1) (prodCoord k n ^ K)
        (SetLike.mul_mem_graded hqMem h.2)
        (by simpa [mul_comm] using SetLike.pow_mem_graded K (prodCoord_mem k n))
        (Proj.basicOpen (projGrading k n) (prodCoord k n))
        (fun x hx hmem ↦ hx (x.isPrime.mem_of_pow_mem K hmem)) := by
    have hfeq : fProj = twistingMulHom k n m h ≫
        eqToHom (congrArg (Proj.twistingSheaf (projGrading k n)) hd) := by
      rw [show twistingMulHom k n m h = f' from hh]
      simp [f']
    rw [hfeq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    apply Proj.twistingSheaf.ext
    intro (x : Proj.basicOpen (projGrading k n) (prodCoord k n))
    let _ := x.1.isPrime
    refine (twistingSheaf_eqToHom_app_apply k n hd _ _ x).trans ?_
    rw [twistingMulHom_app, Proj.twistingSheaf.mul_apply]
    change Localization.mk q
          ⟨prodCoord k n ^ K, fun hmem ↦ x.2 (x.1.isPrime.mem_of_pow_mem K hmem)⟩ *
        Localization.mk h.1 1 =
      Localization.mk (q * h.1)
        ⟨prodCoord k n ^ K, fun hmem ↦ x.2 (x.1.isPrime.mem_of_pow_mem K hmem)⟩
    rw [Localization.mk_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    simp [mul_comm]
  rw [hfs, topTraceOnOpen_const, map_mul, Module.Basis.equivMvPolynomial_symmetricAlgebra_apply,
    ← hqAdd, MvPolynomial.coeff_monomial_mul, one_mul]
  exact ha_ne

private lemma projYonedaPairing_twistingSheaf_top_bijective (m : ℤ) :
    Function.Bijective
      (projYonedaPairing k n (pTwist k n m) (n + 1) le_rfl) := by
  let P := projScheme k n
  let ω := pTwist k n (-(n + 2 : ℤ))
  let F := pTwist k n m
  rcases lt_or_ge (-(n + 2 : ℤ)) m with hm | hm
  · have h1 : Subsingleton (Ext.{u} F ω (n + 1 - (n + 1))) := by
      rw [Nat.sub_self]
      have _ : Subsingleton (Ext.{u} (structureModule P) (pTwist k n (-(n + 2 : ℤ) - m)) 0) :=
        (pTwistExtFacts k n (-(n + 2 : ℤ) - m)).2.1 (by omega)
      exact (extTwistingLinearEquiv k n m (-(n + 2 : ℤ)) 0).toEquiv.subsingleton
    have h2 : Subsingleton (Ext.{u} (structureModule P) F (n + 1)) :=
      (pTwistExtFacts k n m).1 hm
    have h3 : Subsingleton (Module.Dual k (Ext.{u} (structureModule P) F (n + 1))) :=
      ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hinj : Function.Injective (projYonedaPairing k n F (n + 1) le_rfl) := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      by_contra hne
      have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
      let f : F ⟶ ω := Ext.linearEquiv₀ (R := k) (hsub ▸ α)
      have hfne : f ≠ 0 := by
        intro hf0
        apply hne
        have h0 : hsub ▸ α = 0 :=
          (Ext.linearEquiv₀ (R := k)).injective (by simpa [f] using hf0)
        have hcast : ∀ {r : ℕ} (hr : r = 0) (γ : Ext.{u} F ω r),
            hr ▸ γ = 0 → γ = 0 := by
          rintro _ rfl γ h; exact h
        exact hcast hsub α h0
      obtain ⟨xExt, hxne⟩ := exists_top_section_nonzero_trace k n m hm f hfne
      have hval0 : projYonedaPairing k n F (n + 1) le_rfl α xExt = 0 := by
        rw [hα]; rfl
      have hpair : projYonedaPairing k n F (n + 1) le_rfl α xExt =
          projTopTraceExt k n (xExt.comp (Ext.mk₀ f) (add_zero (n + 1))) := by
        rw [projYonedaPairing_apply]
        have hcomp : ∀ (r : ℕ) (hr : r = 0) (γ : Ext.{u} F ω r)
            (hsum : n + 1 + r = n + 1),
            xExt.comp γ hsum =
              xExt.comp (Ext.mk₀ (Ext.linearEquiv₀ (R := k) (hr ▸ γ)))
                (add_zero (n + 1)) := by
          rintro _ rfl γ _
          rw [Ext.mk₀_linearEquiv₀_apply]
        rw [hcomp (n + 1 - (n + 1)) hsub α (Nat.add_sub_of_le le_rfl)]
      exact hxne (hpair.symm.trans hval0)
    have hfin1 : Module.Finite k (Ext.{u} F ω (n + 1 - (n + 1))) := by
      rw [Nat.sub_self]
      have _ : Module.Finite k
          (Ext.{u} (structureModule P) (pTwist k n (-(n + 2 : ℤ) - m)) 0) :=
        (pTwistExtFacts k n _).2.2.2.1 0
      exact Module.Finite.equiv (extTwistingLinearEquiv k n m (-(n + 2 : ℤ)) 0).symm
    have hfinF : Module.Finite k (Ext.{u} (structureModule P) F (n + 1)) :=
      (pTwistExtFacts k n m).2.2.2.1 (n + 1)
    have hfin2 : Module.Finite k (Module.Dual k (Ext.{u} (structureModule P) F (n + 1))) :=
      inferInstance
    have hrank : Module.finrank k (Ext.{u} F ω (n + 1 - (n + 1))) =
        Module.finrank k (Module.Dual k (Ext.{u} (structureModule P) F (n + 1))) := by
      rw [Nat.sub_self]
      obtain ⟨eDual⟩ := (pTwistExtFacts k n m).2.2.2.2
      have hcomm : -(n + 2 : ℤ) - m = -m - (n + 2 : ℤ) := by ring
      let e1 : Ext.{u} F ω 0 ≃ₗ[k]
          Ext.{u} (structureModule P) (pTwist k n (-m - (n + 2 : ℤ))) 0 :=
        (extTwistingLinearEquiv k n m (-(n + 2 : ℤ)) 0).trans
          (pTwistExtEquivOfEq k n hcomm 0)
      have _ : Module.Finite k
          (Ext.{u} (structureModule P) (pTwist k n (-m - (n + 2 : ℤ))) 0) :=
        (pTwistExtFacts k n _).2.2.2.1 0
      calc Module.finrank k (Ext.{u} F ω 0)
          = Module.finrank k (Ext.{u} (structureModule P) (pTwist k n (-m - (n + 2 : ℤ))) 0) :=
            e1.finrank_eq
        _ = Module.finrank k (Module.Dual k
              (Ext.{u} (structureModule P) (pTwist k n (-m - (n + 2 : ℤ))) 0)) :=
            (Subspace.dual_finrank_eq).symm
        _ = Module.finrank k (Ext.{u} (structureModule P) F (n + 1)) :=
            eDual.symm.finrank_eq
        _ = Module.finrank k (Module.Dual k (Ext.{u} (structureModule P) F (n + 1))) :=
            (Subspace.dual_finrank_eq).symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

private def idToTensorLeftNatTrans {C : Type*} [Category C] [MonoidalCategory C]
    {A : C} (f : 𝟙_ C ⟶ A) : 𝟭 C ⟶ MonoidalCategory.tensorLeft A where
  app M := (λ_ M).inv ≫ (f ▷ M)
  naturality _ _ h := by
    simp only [Functor.id_obj, Functor.id_map, Category.assoc]
    rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalCategory.whisker_exchange]
    rfl

private lemma idToTensorLeftNatTrans_app_unit {C : Type*} [Category C] [MonoidalCategory C]
    {A : C} (f : 𝟙_ C ⟶ A) :
    (idToTensorLeftNatTrans f).app (𝟙_ C) = f ≫ (ρ_ A).inv := by
  change (λ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) = f ≫ (ρ_ A).inv
  rw [MonoidalCategory.unitors_inv_equal, ← MonoidalCategory.rightUnitor_inv_naturality]

private def monoidalRightUnitorUnitIso {X : Scheme.{u}} (F : X.Modules) :
    F ≅ (MonoidalCategory.tensorLeft F).obj (structureModule X) :=
  (ρ_ F).symm ≪≫ (MonoidalCategory.tensorLeft F).mapIso (structureModuleIsoTensorUnit X).symm

private def monoidalUnitHomEquiv {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {F G ω : X.Modules} (u₂ : (MonoidalCategory.tensorLeft F).obj G ≅ ω)
    [(MonoidalCategory.tensorRight G).IsEquivalence]
    [(MonoidalCategory.tensorRight G).Additive] :
    (structureModule X ⟶ F) ≃ₗ[k] (G ⟶ ω) where
  toFun f :=
    (λ_ G).inv ≫
      (MonoidalCategory.tensorRight G).map ((structureModuleIsoTensorUnit X).inv ≫ f) ≫
      u₂.hom
  invFun g := (structureModuleIsoTensorUnit X).hom ≫
    (MonoidalCategory.tensorRight G).preimage ((λ_ G).hom ≫ g ≫ u₂.inv)
  left_inv f := by
    dsimp only
    have hpre : (MonoidalCategory.tensorRight G).preimage
        ((λ_ G).hom ≫ ((λ_ G).inv ≫
          (MonoidalCategory.tensorRight G).map ((structureModuleIsoTensorUnit X).inv ≫ f) ≫
            u₂.hom) ≫ u₂.inv) =
        (structureModuleIsoTensorUnit X).inv ≫ f := by
      apply (MonoidalCategory.tensorRight G).map_injective
      rw [Functor.map_preimage]
      simp
    rw [hpre, Iso.hom_inv_id_assoc]
  right_inv g := by
    dsimp only
    rw [Iso.inv_hom_id_assoc, Functor.map_preimage]
    simp
  map_add' f₁ f₂ := by
    rw [Preadditive.comp_add, (MonoidalCategory.tensorRight G).map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    rw [Linear.comp_smul, RingHom.id_apply, (MonoidalCategory.tensorRight G).map_smul,
      Linear.smul_comp, Linear.comp_smul]

private lemma monoidal_transpose_ext_comp {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {F G ω : X.Modules}
    (u₂ : (MonoidalCategory.tensorLeft F).obj G ≅ ω)
    [(MonoidalCategory.tensorLeft F).Additive]
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft F)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft F)]
    [(MonoidalCategory.tensorRight G).IsEquivalence]
    [(MonoidalCategory.tensorRight G).Additive]
    (f : structureModule X ⟶ F) (d : ℕ) (α0 : Ext.{u} (structureModule X) G d) :
    (Ext.mk₀ f).comp
        ((Ext.mk₀ (monoidalRightUnitorUnitIso F).hom).comp
          ((α0.mapExactFunctor (MonoidalCategory.tensorLeft F)).comp
            (Ext.mk₀ u₂.hom) (add_zero d)) (zero_add d))
        (zero_add d) =
      α0.comp (Ext.mk₀ (monoidalUnitHomEquiv (k := k) u₂ f)) (add_zero d) := by
  let f' : 𝟙_ X.Modules ⟶ F := (structureModuleIsoTensorUnit X).inv ≫ f
  let τ : 𝟭 X.Modules ⟶ MonoidalCategory.tensorLeft F := idToTensorLeftNatTrans f'
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp α0 τ
  rw [Ext.id_mapExactFunctor] at hnat
  have hτ_unit : τ.app (structureModule X) = f ≫ (monoidalRightUnitorUnitIso F).hom := by
    have hnatτ := τ.naturality (structureModuleIsoTensorUnit X).symm.hom
    have happ := idToTensorLeftNatTrans_app_unit f'
    have hinv : τ.app (structureModule X) =
        (structureModuleIsoTensorUnit X).hom ≫ τ.app (𝟙_ X.Modules) ≫
          (MonoidalCategory.tensorLeft F).map (structureModuleIsoTensorUnit X).inv := by
      have h1 := congrArg (fun φ ↦ (structureModuleIsoTensorUnit X).hom ≫ φ) hnatτ
      simpa [Iso.hom_inv_id_assoc] using h1
    rw [hinv, happ]
    simp only [monoidalRightUnitorUnitIso, Iso.trans_hom, Iso.symm_hom, f', Category.assoc,
      Iso.hom_inv_id_assoc]
    rfl
  have hτ_G : τ.app G ≫ u₂.hom = monoidalUnitHomEquiv (k := k) u₂ f := Category.assoc _ _ _
  rw [← Ext.comp_assoc (Ext.mk₀ f) (Ext.mk₀ (monoidalRightUnitorUnitIso F).hom) _
      (zero_add 0) (zero_add d) (zero_add d),
    Ext.mk₀_comp_mk₀, ← hτ_unit,
    ← Ext.comp_assoc (Ext.mk₀ (τ.app (structureModule X)))
      (α0.mapExactFunctor (MonoidalCategory.tensorLeft F)) (Ext.mk₀ u₂.hom)
      (zero_add d) (add_zero d) (by omega),
    ← hnat, Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero d), Ext.mk₀_comp_mk₀, hτ_G]

/-- Degree-`0` bijectivity on `𝒪(m)` via the monoidal transpose trick
(`Ext.mapExactFunctor_comp_mk₀_natTransApp`). -/
private lemma projYonedaPairing_twistingSheaf_zero_bijective (m : ℤ) :
    Function.Bijective
      (projYonedaPairing k n (pTwist k n m) 0 (Nat.zero_le _)) := by
  let P := projScheme k n
  let ω : P.Modules := pTwist k n (-(n + 2 : ℤ))
  let F : P.Modules := pTwist k n m
  let G : P.Modules := pTwist k n (-m - (n + 2 : ℤ))
  let u₁ : F ≅ (MonoidalCategory.tensorLeft F).obj (structureModule P) :=
    monoidalRightUnitorUnitIso F
  let u₂ : (MonoidalCategory.tensorLeft F).obj G ≅ ω :=
    twistTensorIso k n m (-m - (n + 2 : ℤ)) ≪≫
      eqToIso (congrArg (pTwist k n) (by ring))
  let eExt : Ext.{u} (structureModule P) G (n + 1) ≃ₗ[k] Ext.{u} F ω (n + 1) :=
    (twistExtLinearEquiv k n m (structureModule P) G (n + 1)).trans
      (TauCeti.extLinearEquivOfIso k u₁.symm u₂ (n + 1))
  let eHom : (structureModule P ⟶ F) ≃ₗ[k] (G ⟶ ω) :=
    monoidalUnitHomEquiv (k := k) u₂
  let eH0 : Ext.{u} (structureModule P) F 0 ≃ₗ[k] Ext.{u} G ω (n + 1 - (n + 1)) :=
    (Ext.linearEquiv₀ (R := k)).trans <|
      eHom.trans <|
        (Ext.linearEquiv₀ (R := k)).symm.trans
          (extLinearEquivOfEq (k := k) G ω (Nat.sub_self (n + 1)).symm)
  have hbijTop := projYonedaPairing_twistingSheaf_top_bijective k n (-m - (n + 2 : ℤ))
  let eTop : Ext.{u} G ω (n + 1 - (n + 1)) ≃ₗ[k]
      Module.Dual k (Ext.{u} (structureModule P) G (n + 1)) :=
    LinearEquiv.ofBijective _ hbijTop
  have _ : Module.Finite k (Ext.{u} (structureModule P) G (n + 1)) :=
    (pTwistExtFacts k n _).2.2.2.1 (n + 1)
  let eEval : Ext.{u} (structureModule P) G (n + 1) ≃ₗ[k]
      Module.Dual k (Module.Dual k (Ext.{u} (structureModule P) G (n + 1))) :=
    Module.evalEquiv k (Ext.{u} (structureModule P) G (n + 1))
  let eDual : Module.Dual k (Module.Dual k (Ext.{u} (structureModule P) G (n + 1))) ≃ₗ[k]
      Module.Dual k (Ext.{u} (structureModule P) F 0) :=
    (eH0.trans eTop).dualMap
  let eExpected : Ext.{u} F ω (n + 1 - 0) ≃ₗ[k]
      Module.Dual k (Ext.{u} (structureModule P) F 0) :=
    eExt.symm.trans (eEval.trans eDual)
  suffices hEq : projYonedaPairing k n F 0 (Nat.zero_le _) = eExpected.toLinearMap by
    rw [hEq]
    exact eExpected.bijective
  ext α x
  let α0 : Ext.{u} (structureModule P) G (n + 1) := eExt.symm α
  have hαeq : α = eExt α0 := (eExt.apply_symm_apply α).symm
  let f : structureModule P ⟶ F := Ext.linearEquiv₀ (R := k) x
  have hf_mk : Ext.mk₀ f = x := Ext.mk₀_linearEquiv₀_apply (R := k) x
  have hcomp_eq : (Ext.mk₀ f).comp (eExt α0) (zero_add (n + 1)) =
      α0.comp (Ext.mk₀ (eHom f)) (add_zero (n + 1)) := by
    have heH : eExt α0 =
        (Ext.mk₀ u₁.hom).comp
          ((α0.mapExactFunctor (MonoidalCategory.tensorLeft F)).comp
            (Ext.mk₀ u₂.hom) (add_zero (n + 1)))
          (zero_add (n + 1)) := by
      simp only [eExt, LinearEquiv.trans_apply, TauCeti.extLinearEquivOfIso_apply, Iso.symm_inv]
      rw [twistExtLinearEquiv_apply]
    rw [heH]
    exact monoidal_transpose_ext_comp (k := k) u₂ f (n + 1) α0
  have hL : projYonedaPairing k n F 0 (Nat.zero_le _) α x =
      projTopTraceExt k n (α0.comp (Ext.mk₀ (eHom f)) (add_zero (n + 1))) := by
    rw [projYonedaPairing_apply, hαeq]
    congr 1
    simpa [hf_mk] using hcomp_eq
  have hR : eExpected α x =
      projTopTraceExt k n (α0.comp (Ext.mk₀ (eHom f)) (add_zero (n + 1))) := by
    dsimp only [eExpected, eDual, eEval, eTop, eH0, LinearEquiv.trans_apply,
      LinearEquiv.dualMap_apply, LinearEquiv.ofBijective_apply, Module.evalEquiv_apply,
      Module.Dual.eval_apply]
    change projYonedaPairing k n G (n + 1) le_rfl
      (extLinearEquivOfEq (k := k) G ω (Nat.sub_self (n + 1)).symm
        ((Ext.linearEquiv₀ (R := k)).symm (eHom f))) α0 = _
    rw [projYonedaPairing_apply]
    congr 1
    have hcast : ∀ (r : ℕ) (hr : 0 = r) (hsum : n + 1 + r = n + 1) (g : Ext.{u} G ω 0),
        α0.comp (extLinearEquivOfEq (k := k) G ω hr g) hsum =
          α0.comp g (add_zero (n + 1)) := by
      rintro _ rfl _ g
      rw [extLinearEquivOfEq_rfl]
    exact hcast (n + 1 - (n + 1)) (Nat.sub_self (n + 1)).symm (Nat.add_sub_of_le le_rfl)
      (Ext.mk₀ (eHom f))
  exact hL.trans hR.symm

/-- `projYonedaPairing` is bijective for every twisting sheaf `𝒪(m)` and every `q ≤ n + 1`. -/
private lemma projYonedaPairing_twistingSheaf_bijective (m : ℤ) (q : ℕ) (hq : q ≤ n + 1) :
    Function.Bijective
      (projYonedaPairing k n (pTwist k n m) q hq) := by
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
  · exact projYonedaPairing_twistingSheaf_zero_bijective k n m
  · rcases eq_or_lt_of_le hq with rfl | hqn
    · exact projYonedaPairing_twistingSheaf_top_bijective k n m
    · have h1 : Subsingleton (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) q) :=
        (pTwistExtFacts k n m).2.2.1 q hq0 hqn
      have h2 : Subsingleton (Ext.{u} (pTwist k n m)
          (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q)) := by
        have _ : Subsingleton (Ext.{u} (structureModule (projScheme k n))
            (pTwist k n (-(n + 2 : ℤ) - m)) (n + 1 - q)) :=
          (pTwistExtFacts k n _).2.2.1 (n + 1 - q) (by omega) (by omega)
        exact (extTwistingLinearEquiv k n m (-(n + 2 : ℤ)) (n + 1 - q)).toEquiv.subsingleton
      have h4 : Subsingleton
          (Module.Dual k (Ext.{u} (structureModule (projScheme k n)) (pTwist k n m) q)) :=
        ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Finite direct sum `𝒪(m)^r` (iterated binary biproduct) on `projScheme k n`. -/
private def twistingSum (m : ℤ) : ℕ → (projScheme k n).Modules
  | 0 => 0
  | r + 1 => pTwist k n m ⊞ twistingSum m r

private instance instIsCoherentTwistingSum (m : ℤ) :
    ∀ r : ℕ, (twistingSum k n m r).IsCoherent
  | 0 => Scheme.Modules.IsCoherent.of_isZero (Limits.isZero_zero _)
  | r + 1 => by
    have _ : (twistingSum k n m r).IsCoherent := instIsCoherentTwistingSum m r
    change (pTwist k n m ⊞ twistingSum k n m r).IsCoherent
    infer_instance

/-- Bijectivity of `projYonedaPairing` passes to finite biproducts `A ⊞ B`. -/
private lemma projYonedaPairing_biprod_bijective {A B : (projScheme k n).Modules}
    (q : ℕ) (hq : q ≤ n + 1)
    (hA : Function.Bijective (projYonedaPairing k n A q hq))
    (hB : Function.Bijective (projYonedaPairing k n B q hq)) :
    Function.Bijective (projYonedaPairing k n (A ⊞ B) q hq) := by
  let P := projScheme k n
  let ω := pTwist k n (-(n + 2 : ℤ))
  let S : ShortComplex P.Modules :=
    ShortComplex.mk (biprod.inl (X := A) (Y := B)) (biprod.snd (X := A) (Y := B)) biprod.inl_snd
  have hS : S.ShortExact := ShortComplex.Splitting.shortExact
    { r := biprod.fst (X := A) (Y := B)
      s := biprod.inr (X := A) (Y := B)
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  let f₁ := Ext.bilinearCompOfLinear k (A ⊞ B) B ω 0 (n + 1 - q) (n + 1 - q)
    (zero_add _) (Ext.mk₀ (biprod.snd (X := A) (Y := B)))
  let f₂ := Ext.bilinearCompOfLinear k A (A ⊞ B) ω 0 (n + 1 - q) (n + 1 - q)
    (zero_add _) (Ext.mk₀ (biprod.inl (X := A) (Y := B)))
  let g₁ := (extPostcomp k n (biprod.snd (X := A) (Y := B)) q).dualMap
  let g₂ := (extPostcomp k n (biprod.inl (X := A) (Y := B)) q).dualMap
  have hf₂_surj : Function.Surjective f₂ := fun x ↦ by
    refine ⟨(Ext.mk₀ (biprod.fst (X := A) (Y := B))).comp x (zero_add _), ?_⟩
    dsimp only [f₂]
    rw [Ext.bilinearCompOfLinear_apply_apply,
      ← Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add _),
      Ext.mk₀_comp_mk₀, biprod.inl_fst, Ext.mk₀_id_comp]
  have hg₁_inj : Function.Injective g₁ := dualMap_injective_of_surjective fun y ↦ by
    refine ⟨extPostcomp k n (biprod.inr (X := A) (Y := B)) q y, ?_⟩
    rw [extPostcomp_apply, extPostcomp_apply,
      Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero q),
      Ext.mk₀_comp_mk₀, biprod.inr_snd, Ext.comp_mk₀_id]
  have hc₁ : g₁.comp (projYonedaPairing k n B q hq) =
      (projYonedaPairing k n (A ⊞ B) q hq).comp f₁ := by
    ext α x
    exact (congrArg (fun ψ ↦ ψ x)
      (projYonedaPairing_precomp k n (biprod.snd (X := A) (Y := B)) q hq α)).symm
  have hc₂ : g₂.comp (projYonedaPairing k n (A ⊞ B) q hq) =
      (projYonedaPairing k n A q hq).comp f₂ := by
    ext α x
    exact (congrArg (fun ψ ↦ ψ x)
      (projYonedaPairing_precomp k n (biprod.inl (X := A) (Y := B)) q hq α)).symm
  have hfex : Function.Exact f₁ f₂ := ext_precomp_linear_exact₂ k n hS ω (n + 1 - q)
  have hgex : Function.Exact g₁ g₂ := exact_dualMap_of_exact (ext_covariant_exact₂ k n hS q)
  refine ⟨fun {x y} hxy ↦ ?_, fun ψ ↦ ?_⟩
  · have h2 : f₂ (x - y) = 0 := hA.1 (by
      rw [map_zero, ← LinearMap.comp_apply, ← hc₂, LinearMap.comp_apply, map_sub, hxy,
        sub_self, map_zero])
    obtain ⟨z, hz⟩ := (hfex (x - y)).mp h2
    have hz0 : z = 0 := hB.1 (hg₁_inj (by
      rw [map_zero, map_zero, ← LinearMap.comp_apply, hc₁, LinearMap.comp_apply, hz, map_sub,
        hxy, sub_self]))
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · obtain ⟨a, ha⟩ := hA.2 (g₂ ψ)
    obtain ⟨u, hu⟩ := hf₂_surj a
    have hdiff : g₂ (ψ - projYonedaPairing k n (A ⊞ B) q hq u) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hc₂, LinearMap.comp_apply, hu, ha, sub_self]
    obtain ⟨b, hb⟩ := (hgex _).mp hdiff
    obtain ⟨v, hv⟩ := hB.2 b
    refine ⟨u + f₁ v, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← hc₁, LinearMap.comp_apply, hv, hb, add_sub_cancel]

private lemma projYonedaPairing_twistingSum_bijective (m : ℤ) (r q : ℕ) (hq : q ≤ n + 1) :
    Function.Bijective (projYonedaPairing k n (twistingSum k n m r) q hq) := by
  induction r with
  | zero =>
    have h1 : Subsingleton (Ext.{u} (twistingSum k n m 0)
        (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q)) := by
      refine ⟨fun a b ↦ ?_⟩
      have h01 : (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0) = 𝟙 _ :=
        (Limits.isZero_zero _).eq_of_src _ _
      have ha : a = (Ext.mk₀ (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0)).comp a
          (zero_add _) := by rw [h01, Ext.mk₀_id_comp]
      have hb : b = (Ext.mk₀ (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0)).comp b
          (zero_add _) := by rw [h01, Ext.mk₀_id_comp]
      rw [ha, hb, Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp]
    have h2 : Subsingleton
        (Ext.{u} (structureModule (projScheme k n)) (twistingSum k n m 0) q) := by
      refine ⟨fun a b ↦ ?_⟩
      have h01 : (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0) = 𝟙 _ :=
        (Limits.isZero_zero _).eq_of_src _ _
      have ha : a = a.comp (Ext.mk₀ (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0))
          (add_zero _) := by rw [h01, Ext.comp_mk₀_id]
      have hb : b = b.comp (Ext.mk₀ (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0))
          (add_zero _) := by rw [h01, Ext.comp_mk₀_id]
      rw [ha, hb, Ext.mk₀_zero, Ext.comp_zero, Ext.comp_zero]
    have h3 : Subsingleton
        (Module.Dual k (Ext.{u} (structureModule (projScheme k n)) (twistingSum k n m 0) q)) :=
      ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ r ih =>
    exact projYonedaPairing_biprod_bijective k n q hq
      (projYonedaPairing_twistingSheaf_bijective k n m q hq) ih

/-! ### 3. Elementary Serre's Theorem A on `ℙ^{n+1}_k` -/

/-- Transition function `x_α / x_β` on `D₊(x_β)`. -/
private def pCoordRatioOnChart (α β : Fin (n + 2)) :
    Γ(Proj (projGrading k n), pOpen k n β) :=
  Proj.awayToSection (projGrading k n) (pCoord k n β)
    (HomogeneousLocalization.Away.mk (projGrading k n) (pCoord_mem k n β) 1
      (pCoord k n α) (by rw [one_smul]; exact pCoord_mem k n α))

private lemma pCoordRatioOnChart_val (α β : Fin (n + 2))
    (x : pOpen k n β) :
    ((pCoordRatioOnChart k n α β).1 x).val =
      Localization.mk (pCoord k n α) ⟨pCoord k n β, x.2⟩ := by
  have h := Proj.val_awayToSection_mk_apply (𝒜 := projGrading k n)
    (pCoord_mem k n β) 1 (pCoord k n α) (by rw [one_smul]; exact pCoord_mem k n α) x
  refine h.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_))
  simp

private lemma pCoordRatioOnChart_self (α : Fin (n + 2)) :
    pCoordRatioOnChart k n α α = 1 := by
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  have hL := pCoordRatioOnChart_val k n α α x
  have hR : ((1 : Γ(Proj (projGrading k n), pOpen k n α)).1 x).val = 1 :=
    HomogeneousLocalization.val_one
  refine hL.trans (Eq.trans ?_ hR.symm)
  exact Localization.mk_self ⟨pCoord k n α, x.2⟩

private lemma basicOpen_pCoordRatioOnChart (α β : Fin (n + 2)) :
    (Proj (projGrading k n)).basicOpen (pCoordRatioOnChart k n α β) =
      pOpen k n α ⊓ pOpen k n β := by
  dsimp only [pCoordRatioOnChart]
  rw [Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul, inf_comm]

private lemma schemePresheaf_map_comp_apply {X : Scheme.{u}} {U V W : X.Opens}
    (h1 : U ≤ V) (h2 : V ≤ W) (s : Γ(X, W)) :
    X.presheaf.map (homOfLE h1).op (X.presheaf.map (homOfLE h2).op s) =
      X.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]; rfl

private lemma schemePresheaf_map_pow {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (s : Γ(X, V)) (m : ℕ) :
    X.presheaf.map (homOfLE h).op (s ^ m) =
      (X.presheaf.map (homOfLE h).op s) ^ m :=
  map_pow (X.presheaf.map (homOfLE h).op).hom s m

private lemma schemePresheaf_map_mul {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (s t : Γ(X, V)) :
    X.presheaf.map (homOfLE h).op (s * t) =
      X.presheaf.map (homOfLE h).op s * X.presheaf.map (homOfLE h).op t :=
  map_mul (X.presheaf.map (homOfLE h).op).hom s t

/-- On `D₊(x_β) ∩ D₊(x_γ)`, `(x_α / x_γ)^K = (x_β / x_γ)^K * (x_α / x_β)^K`. -/
private lemma pCoordRatio_overlap_right (α β γ : Fin (n + 2)) (K : ℕ) :
    (Proj (projGrading k n)).presheaf.map
        (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
        (pCoordRatioOnChart k n α γ ^ K) =
      (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
          (pCoordRatioOnChart k n β γ ^ K) *
        (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_left : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n β)).op
          (pCoordRatioOnChart k n α β ^ K) := by
  have h1 : (Proj (projGrading k n)).presheaf.map
        (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
        (pCoordRatioOnChart k n α γ) =
      (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
          (pCoordRatioOnChart k n β γ) *
        (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_left : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n β)).op
          (pCoordRatioOnChart k n α β) := by
    apply Subtype.ext
    funext (x : ↥(pOpen k n β ⊓ pOpen k n γ))
    apply HomogeneousLocalization.val_injective
    let _ := x.1.isPrime
    have hL : (((Proj (projGrading k n)).presheaf.map
        (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
        (pCoordRatioOnChart k n α γ)).1 x).val =
        Localization.mk (pCoord k n α) ⟨pCoord k n γ, x.2.2⟩ :=
      pCoordRatioOnChart_val k n α γ ⟨x.1, x.2.2⟩
    have hR : ((((Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
          (pCoordRatioOnChart k n β γ) *
        (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_left : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n β)).op
          (pCoordRatioOnChart k n α β)).1 x).val) =
        Localization.mk (pCoord k n β) ⟨pCoord k n γ, x.2.2⟩ *
          Localization.mk (pCoord k n α) ⟨pCoord k n β, x.2.1⟩ :=
      (HomogeneousLocalization.val_mul _ _).trans
        (congrArg₂ (· * ·) (pCoordRatioOnChart_val k n β γ ⟨x.1, x.2.2⟩)
          (pCoordRatioOnChart_val k n α β ⟨x.1, x.2.1⟩))
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [Localization.mk_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    simp only [Submonoid.coe_mul]
    ring
  rw [schemePresheaf_map_pow, schemePresheaf_map_pow, schemePresheaf_map_pow, ← mul_pow, h1]

private lemma chartGenerator_neg_overlap_graded {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f g : A)
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (K : ℕ) :
    (Proj.twistingSheaf 𝒜 (-(K : ℤ))).presheaf.map
        (homOfLE (inf_le_right : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤
          Proj.basicOpen 𝒜 g)).op
        (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) g hg (Proj.basicOpen 𝒜 g) le_rfl) =
      (Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤
            Proj.basicOpen 𝒜 g)).op
          (Proj.awayToSection 𝒜 g
            (HomogeneousLocalization.Away.mk 𝒜 hg 1 f (by rw [one_smul]; exact hf)) ^ K) •
        (Proj.twistingSheaf 𝒜 (-(K : ℤ))).presheaf.map
          (homOfLE (inf_le_left : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤
            Proj.basicOpen 𝒜 f)).op
          (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) f hf (Proj.basicOpen 𝒜 f) le_rfl) := by
  rw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  apply Proj.twistingSheaf.ext
  intro (x : ↥(Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g))
  let _ := x.1.isPrime
  have hval_pow : ∀ (m : ℕ) (z : HomogeneousLocalization 𝒜
      x.1.asHomogeneousIdeal.toIdeal.primeCompl), (z ^ m).val = z.val ^ m := by
    intro m z
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact HomogeneousLocalization.val_one (𝒜 := 𝒜)
    | succ m ih => rw [pow_succ, pow_succ, HomogeneousLocalization.val_mul, ih]
  have hmk_pow : ∀ (m : ℕ) (r : A) (s : x.1.asHomogeneousIdeal.toIdeal.primeCompl),
      Localization.mk r s ^ m = Localization.mk (r ^ m) (s ^ m) := by
    intro m r s
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero]
      exact (Localization.mk_self (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm
    | succ m ih => rw [pow_succ, ih, Localization.mk_mul, pow_succ, pow_succ]
  have hbase : (((Proj 𝒜).presheaf.map
      (homOfLE (inf_le_right : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤
        Proj.basicOpen 𝒜 g)).op
      (Proj.awayToSection 𝒜 g
        (HomogeneousLocalization.Away.mk 𝒜 hg 1 f (by rw [one_smul]; exact hf)))).1 x).val =
      Localization.mk f ⟨g, x.2.2⟩ := by
    have h := Proj.val_awayToSection_mk_apply (𝒜 := 𝒜)
      hg 1 f (by rw [one_smul]; exact hf) ⟨x.1, x.2.2⟩
    exact h.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)))
  have hpow : (((Proj 𝒜).presheaf.map
      (homOfLE (inf_le_right : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤
        Proj.basicOpen 𝒜 g)).op
      (Proj.awayToSection 𝒜 g
        (HomogeneousLocalization.Away.mk 𝒜 hg 1 f (by rw [one_smul]; exact hf)) ^ K)).1 x).val =
      Localization.mk (f ^ K) ⟨g ^ K, Submonoid.pow_mem _ x.2.2 K⟩ := by
    rw [schemePresheaf_map_pow]
    exact (hval_pow K _).trans (by rw [hbase, hmk_pow]; rfl)
  rw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, hpow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  have h0 : (-(K : ℤ)).toNat = 0 := by omega
  have hK : (-(-(K : ℤ))).toNat = K := by omega
  simp only [h0, hK, pow_zero, mul_one, Submonoid.coe_mul]

private lemma chartGenerator_neg_overlap (K : ℕ) (β γ : Fin (n + 2)) :
    (Proj.twistingSheaf (projGrading k n) (-(K : ℤ))).presheaf.map
        (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
        (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) (pCoord k n γ) (pCoord_mem k n γ)
          (pOpen k n γ) le_rfl) =
      (Proj (projGrading k n)).presheaf.map
          (homOfLE (inf_le_right : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n γ)).op
          (pCoordRatioOnChart k n β γ ^ K) •
        (Proj.twistingSheaf (projGrading k n) (-(K : ℤ))).presheaf.map
          (homOfLE (inf_le_left : pOpen k n β ⊓ pOpen k n γ ≤ pOpen k n β)).op
          (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) (pCoord k n β) (pCoord_mem k n β)
            (pOpen k n β) le_rfl) :=
  chartGenerator_neg_overlap_graded (projGrading k n) (pCoord k n β) (pCoord k n γ)
    (pCoord_mem k n β) (pCoord_mem k n γ) K

private lemma isAffineOpen_pOpen_inf (β γ : Fin (n + 2)) :
    IsAffineOpen (pOpen k n β ⊓ pOpen k n γ) := by
  have heq : pOpen k n β ⊓ pOpen k n γ =
      Proj.basicOpen (projGrading k n) (pCoord k n β * pCoord k n γ) :=
    (Proj.basicOpen_mul (projGrading k n) (pCoord k n β) (pCoord k n γ)).symm
  rw [heq]
  exact Proj.isAffineOpen_basicOpen (projGrading k n) _
    (SetLike.mul_mem_graded (pCoord_mem k n β) (pCoord_mem k n γ)) (by omega)

private lemma modPresheaf_map_comp_apply {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
    (h1 : U ≤ V) (h2 : V ≤ W) (s : Γ(F, W)) :
    F.presheaf.map (homOfLE h1).op (F.presheaf.map (homOfLE h2).op s) =
      F.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  rfl

/-- Clearing denominators on a finite affine cover with multiplicative transition cocycle `r`. -/
private lemma exists_glued_sections_of_cocycle {X : Scheme.{u}}
    {ι : Type*} [Finite ι]
    (U : ι → X.Opens) (hU : ∀ β, IsAffineOpen (U β))
    (hUinf : ∀ β γ, IsAffineOpen (U β ⊓ U γ))
    (r : (α β : ι) → Γ(X, U β))
    (hr_self : ∀ α, r α α = 1)
    (hr_bas : ∀ α β, X.basicOpen (r α β) = U α ⊓ U β)
    (hr_ov : ∀ α β γ (m : ℕ),
      X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r α γ ^ m) =
        X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ m) *
          X.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (r α β ^ m))
    (F : X.Modules) [F.IsQuasicoherent] (α : ι) (s : Γ(F, U α)) :
    ∃ (K : ℕ) (u : ∀ β, Γ(F, U β)), u α = s ∧
      ∀ β γ, F.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (u γ) =
        X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ K) •
          F.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (u β) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ β : ι, ∃ (N : ℕ) (t : Γ(F, U β)),
      F.presheaf.map (homOfLE (Scheme.basicOpen_le X (r α β))).op t =
        X.presheaf.map (homOfLE (Scheme.basicOpen_le X (r α β))).op (r α β ^ N) •
          F.presheaf.map (homOfLE (by rw [hr_bas]; exact inf_le_left)).op s ∧
        ((hβα : β = α) → N = 0 ∧ hβα ▸ t = s) := by
    intro β
    by_cases hβα : β = α
    · subst hβα
      refine ⟨0, s, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
      simp only [pow_zero, map_one, one_smul]
    · obtain ⟨N, t, ht⟩ := Scheme.Modules.exists_pow_smul_eq_map (M := F)
        (hU β) (r α β) rfl (Scheme.basicOpen_le X (r α β))
        (F.presheaf.map (homOfLE (by rw [hr_bas]; exact inf_le_left)).op s)
      exact ⟨N, t, by rw [schemePresheaf_map_pow]; exact ht.symm, fun h ↦ absurd h hβα⟩
  choose Nβ tβ htβ htα using hex
  let N : ℕ := Finset.univ.sup Nβ
  let v (β : ι) : Γ(F, U β) := (r α β ^ (N - Nβ β)) • tβ β
  have hv_α : v α = s := by
    obtain ⟨_, ht0⟩ := htα α rfl
    dsimp only [v]
    rw [hr_self, one_pow, one_smul]
    exact ht0
  have hv_on_basic (β : ι) :
      F.presheaf.map (homOfLE (inf_le_right : U α ⊓ U β ≤ U β)).op (v β) =
        X.presheaf.map (homOfLE (inf_le_right : U α ⊓ U β ≤ U β)).op (r α β ^ N) •
          F.presheaf.map (homOfLE (inf_le_left : U α ⊓ U β ≤ U α)).op s := by
    have hle : U α ⊓ U β ≤ X.basicOpen (r α β) := by rw [hr_bas]
    have h1 := congrArg (F.presheaf.map (homOfLE hle).op) (htβ β)
    rw [modPresheaf_map_comp_apply, Scheme.Modules.map_smul, modPresheaf_map_comp_apply,
      schemePresheaf_map_comp_apply] at h1
    dsimp only [v]
    rw [Scheme.Modules.map_smul, h1, ← mul_smul, ← schemePresheaf_map_mul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := Nβ) (Finset.mem_univ β))]
  have hdiff : ∀ p : ι × ι, ∃ M : ℕ,
      (X.presheaf.map (homOfLE (inf_le_right : U p.1 ⊓ U p.2 ≤ U p.2)).op (r α p.2)) ^ M •
        (F.presheaf.map (homOfLE (inf_le_right : U p.1 ⊓ U p.2 ≤ U p.2)).op (v p.2) -
          X.presheaf.map (homOfLE (inf_le_right : U p.1 ⊓ U p.2 ≤ U p.2)).op (r p.1 p.2 ^ N) •
            F.presheaf.map (homOfLE (inf_le_left : U p.1 ⊓ U p.2 ≤ U p.1)).op (v p.1)) = 0 := by
    rintro ⟨β, γ⟩
    let hbg : Γ(X, U β ⊓ U γ) :=
      X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r α γ)
    have hbas : X.basicOpen hbg = U α ⊓ (U β ⊓ U γ) := by
      rw [Scheme.basicOpen_res, hr_bas]
      ext x; simp only [Opens.coe_inf, Set.mem_inter_iff]; tauto
    have hle_αγ : X.basicOpen hbg ≤ U α ⊓ U γ := by
      rw [hbas]; exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have hle_αβ : X.basicOpen hbg ≤ U α ⊓ U β := by
      rw [hbas]; exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    have hle_βγ : X.basicOpen hbg ≤ U β ⊓ U γ := Scheme.basicOpen_le X hbg
    refine F.exists_pow_smul_eq_zero_of_isCompact (hUinf β γ).isCompact hbg _ ?_
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub]
    have hsub1 : F.presheaf.map (homOfLE hle_βγ).op
        (F.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (v γ)) =
        F.presheaf.map (homOfLE (hle_βγ.trans inf_le_right)).op (v γ) :=
      modPresheaf_map_comp_apply F hle_βγ inf_le_right (v γ)
    have hsub2 : F.presheaf.map (homOfLE hle_βγ).op
        (X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ N) •
          F.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (v β)) =
        X.presheaf.map (homOfLE hle_βγ).op
            (X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ N)) •
          F.presheaf.map (homOfLE (hle_βγ.trans inf_le_left)).op (v β) := by
      rw [Scheme.Modules.map_smul, modPresheaf_map_comp_apply]
    have hvγ : F.presheaf.map (homOfLE (hle_βγ.trans inf_le_right)).op (v γ) =
        X.presheaf.map (homOfLE (hle_βγ.trans inf_le_right)).op (r α γ ^ N) •
          F.presheaf.map (homOfLE (hle_αγ.trans inf_le_left)).op s := by
      refine (modPresheaf_map_comp_apply F hle_αγ inf_le_right (v γ)).symm.trans ?_
      rw [hv_on_basic γ, Scheme.Modules.map_smul, modPresheaf_map_comp_apply,
        schemePresheaf_map_comp_apply]
    have hvβ : F.presheaf.map (homOfLE (hle_βγ.trans inf_le_left)).op (v β) =
        X.presheaf.map (homOfLE (hle_βγ.trans inf_le_left)).op (r α β ^ N) •
          F.presheaf.map (homOfLE (hle_αγ.trans inf_le_left)).op s := by
      refine (modPresheaf_map_comp_apply F hle_αβ inf_le_right (v β)).symm.trans ?_
      rw [hv_on_basic β, Scheme.Modules.map_smul, modPresheaf_map_comp_apply,
        schemePresheaf_map_comp_apply]
    have hfac : X.presheaf.map (homOfLE (hle_βγ.trans inf_le_right)).op (r α γ ^ N) =
        X.presheaf.map (homOfLE hle_βγ).op
            (X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ N)) *
          X.presheaf.map (homOfLE (hle_βγ.trans inf_le_left)).op (r α β ^ N) := by
      refine (schemePresheaf_map_comp_apply hle_βγ inf_le_right (r α γ ^ N)).symm.trans ?_
      rw [hr_ov α β γ N, schemePresheaf_map_mul,
        schemePresheaf_map_comp_apply hle_βγ inf_le_left]
    rw [hsub1, hsub2, hvγ, hvβ, ← mul_smul, ← hfac, sub_self]
  choose Mbg hMbg using hdiff
  let M : ℕ := Finset.univ.sup Mbg
  let K : ℕ := N + M
  let u (β : ι) : Γ(F, U β) := (r α β ^ M) • v β
  refine ⟨K, u, ?_, fun β γ ↦ ?_⟩
  · dsimp only [u]
    rw [hr_self, one_pow, one_smul, hv_α]
  · have hMle : Mbg (β, γ) ≤ M := Finset.le_sup (f := Mbg) (Finset.mem_univ (β, γ))
    have hkill : (X.presheaf.map
          (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r α γ)) ^ M •
        (F.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (v γ) -
          X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r β γ ^ N) •
            F.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (v β)) = 0 := by
      rw [← Nat.sub_add_cancel hMle, pow_add, mul_smul, hMbg (β, γ), smul_zero]
    rw [smul_sub, sub_eq_zero] at hkill
    have huγ : F.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (u γ) =
        X.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (r α γ ^ M) •
          F.presheaf.map (homOfLE (inf_le_right : U β ⊓ U γ ≤ U γ)).op (v γ) :=
      Scheme.Modules.map_smul F _ (r α γ ^ M) (v γ)
    have huβ : F.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (u β) =
        X.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (r α β ^ M) •
          F.presheaf.map (homOfLE (inf_le_left : U β ⊓ U γ ≤ U β)).op (v β) :=
      Scheme.Modules.map_smul F _ (r α β ^ M) (v β)
    rw [huγ, huβ, schemePresheaf_map_pow, hkill, ← mul_smul, ← mul_smul]
    congr 1
    have hov := hr_ov α β γ M
    rw [schemePresheaf_map_pow] at hov
    rw [hov, mul_assoc, mul_comm (X.presheaf.map (homOfLE inf_le_left).op _), ← mul_assoc,
      ← schemePresheaf_map_mul, ← pow_add, add_comm M N]

/-- Lifting a section `s` of a quasi-coherent sheaf `F` on `D₊(x_α)` to a morphism
`𝒪(-K) ⟶ F` hitting `s` on `D₊(x_α)`. -/
private lemma exists_hom_from_twistingSheaf_of_section
    (F : (Proj (projGrading k n)).Modules) [F.IsQuasicoherent]
    (α : Fin (n + 2)) (s : Γ(F, pOpen k n α)) :
    ∃ (K : ℕ) (φ : Proj.twistingSheaf (projGrading k n) (-(K : ℤ)) ⟶ F),
      φ.app (pOpen k n α)
        (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) (pCoord k n α) (pCoord_mem k n α)
          (pOpen k n α) le_rfl) = s := by
  obtain ⟨K, u, hu_α, hu_ov⟩ := exists_glued_sections_of_cocycle
    (pOpen k n) (isAffineOpen_pOpen k n) (isAffineOpen_pOpen_inf k n)
    (pCoordRatioOnChart k n) (pCoordRatioOnChart_self k n) (basicOpen_pCoordRatioOnChart k n)
    (pCoordRatio_overlap_right k n) F α s
  let L := Proj.twistingSheaf (projGrading k n) (-(K : ℤ))
  let e (β : Fin (n + 2)) : Γ(L, pOpen k n β) :=
    Proj.twistingSheaf.chartGenerator (-(K : ℤ)) (pCoord k n β) (pCoord_mem k n β)
      (pOpen k n β) le_rfl
  obtain ⟨φ, hφ⟩ := homFromLineBundle L F (pOpen k n) (iSup_pOpen_eq_top k n) e u
    (fun β γ ↦ (Proj (projGrading k n)).presheaf.map (homOfLE inf_le_right).op
      (pCoordRatioOnChart k n β γ ^ K))
    (fun β V hV ↦ by
      have hres := Proj.twistingSheaf.res_chartGenerator (-(K : ℤ)) (pCoord k n β)
        (pCoord_mem k n β) (pOpen k n β) le_rfl (homOfLE hV)
      have hfn : (fun a : Γ(Proj (projGrading k n), V) ↦
            a • L.presheaf.map (homOfLE hV).op (e β)) =
          Proj.twistingSheaf.chartSectionsLinearEquiv (-(K : ℤ)) (pCoord k n β)
            (pCoord_mem k n β) V hV := by
        funext a
        rw [hres, Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
      rw [hfn]
      exact (Proj.twistingSheaf.chartSectionsLinearEquiv (-(K : ℤ)) (pCoord k n β)
        (pCoord_mem k n β) V hV).bijective)
    (chartGenerator_neg_overlap k n K) hu_ov
  exact ⟨K, φ, (hφ α).trans hu_α⟩

private def twistingSumProj (m : ℤ) : ℕ → (Proj (projGrading k n)).Modules
  | 0 => 0
  | r + 1 => Proj.twistingSheaf (projGrading k n) m ⊞ twistingSumProj m r

private def twistingSumDescProj (m : ℤ) {F : (Proj (projGrading k n)).Modules} :
    ∀ {r : ℕ}, (Fin r → (Proj.twistingSheaf (projGrading k n) m ⟶ F)) →
      (twistingSumProj k n m r ⟶ F)
  | 0, _ => 0
  | _ + 1, ψ => biprod.desc (ψ 0) (twistingSumDescProj m (fun i ↦ ψ i.succ))

private def twistingSumInlProj (m : ℤ) :
    ∀ {r : ℕ}, Fin r → (Proj.twistingSheaf (projGrading k n) m ⟶ twistingSumProj k n m r)
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases biprod.inl (fun j ↦ twistingSumInlProj m j ≫ biprod.inr) i

private lemma twistingSumInlProj_comp_desc (m : ℤ) {F : (Proj (projGrading k n)).Modules} :
    ∀ {r : ℕ} (ψ : Fin r → (Proj.twistingSheaf (projGrading k n) m ⟶ F)) (i : Fin r),
      twistingSumInlProj k n m i ≫ twistingSumDescProj k n m ψ = ψ i
  | 0, _, i => Fin.elim0 i
  | _ + 1, ψ, i => by
    refine Fin.cases ?_ ?_ i
    · dsimp only [twistingSumProj, twistingSumInlProj, twistingSumDescProj, Fin.cases_zero]
      exact biprod.inl_desc _ _
    · intro j
      dsimp only [twistingSumProj, twistingSumInlProj, twistingSumDescProj, Fin.cases_succ]
      rw [Category.assoc, biprod.inr_desc, twistingSumInlProj_comp_desc]

private lemma shift_chartGenerator_mul_apply {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) (hf : f ∈ 𝒜 1)
    (K Ki : ℕ) (hle : Ki ≤ K) (x : Proj.basicOpen 𝒜 f) :
    (Proj.twistingSheaf.mul 𝒜 (Proj.basicOpen 𝒜 f) (-(K : ℤ)) (K - Ki : ℕ)
      (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) f hf (Proj.basicOpen 𝒜 f) le_rfl)
      (Proj.toTwistingSheaf 𝒜 rfl (Proj.basicOpen 𝒜 f)
        ⟨f ^ (K - Ki), by simpa using SetLike.pow_mem_graded (K - Ki) hf⟩)).1 x =
      (Proj.twistingSheaf.chartGenerator (-(Ki : ℤ))
        f hf (Proj.basicOpen 𝒜 f) le_rfl).1 x := by
  let _ := x.1.isPrime
  rw [Proj.twistingSheaf.mul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.toTwistingSheaf_apply_apply, Proj.twistingSheaf.chartGenerator_apply, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  have h0K : (-(K : ℤ)).toNat = 0 := by omega
  have hKK : (-(-(K : ℤ))).toNat = K := by omega
  have h0i : (-(Ki : ℤ)).toNat = 0 := by omega
  have hKi : (-(-(Ki : ℤ))).toNat = Ki := by omega
  simp only [h0K, hKK, h0i, hKi, pow_zero, one_mul, mul_one]
  rw [← pow_add, Nat.add_sub_cancel' hle]

private lemma shift_chartGenerator_eq (K Ki : ℕ) (hle : Ki ≤ K) (α : Fin (n + 2)) :
    (twistingMulHom k n (-(K : ℤ))
        ⟨pCoord k n α ^ (K - Ki),
          by simpa using SetLike.pow_mem_graded (K - Ki) (pCoord_mem k n α)⟩ ≫
      eqToHom (congrArg (Proj.twistingSheaf (projGrading k n))
        (show (-(K : ℤ)) + ((K - Ki : ℕ) : ℤ) = -(Ki : ℤ) by omega))).app (pOpen k n α)
      (Proj.twistingSheaf.chartGenerator (-(K : ℤ))
        (pCoord k n α) (pCoord_mem k n α) (pOpen k n α) le_rfl) =
    Proj.twistingSheaf.chartGenerator (-(Ki : ℤ))
      (pCoord k n α) (pCoord_mem k n α) (pOpen k n α) le_rfl := by
  have hdeg : (-(K : ℤ)) + ((K - Ki : ℕ) : ℤ) = -(Ki : ℤ) := by omega
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  apply Proj.twistingSheaf.ext
  intro (x : pOpen k n α)
  refine (twistingSheaf_eqToHom_app_apply k n hdeg _ _ x).trans ?_
  rw [twistingMulHom_app]
  exact shift_chartGenerator_mul_apply (projGrading k n) (pCoord k n α) (pCoord_mem k n α)
    K Ki hle x

/-- Elementary Serre's Theorem A on `Proj (projGrading k n)`. -/
private lemma exists_epi_twistingSum_proj (F : (Proj (projGrading k n)).Modules) [F.IsCoherent] :
    ∃ (K r : ℕ) (Φ : twistingSumProj k n (-(K : ℤ)) r ⟶ F), Epi Φ := by
  classical
  let P := Proj (projGrading k n)
  have hgen : ∀ α : Fin (n + 2), ∃ S : Finset Γ(F, pOpen k n α),
      Submodule.span Γ(P, pOpen k n α) (S : Set Γ(F, pOpen k n α)) = ⊤ := fun α ↦ by
    have _ : Module.Finite Γ(P, pOpen k n α) Γ(F, pOpen k n α) :=
      F.finite_sections_of_isAffineOpen (pOpen k n α) (isAffineOpen_pOpen k n α)
    exact Module.Finite.fg_top
  choose S hS using hgen
  let I := Σ α : Fin (n + 2), S α
  let r : ℕ := Fintype.card I
  let eI : Fin r ≃ I := (Fintype.equivFin I).symm
  have hlift : ∀ i : Fin r, ∃ (Ki : ℕ)
      (φ : Proj.twistingSheaf (projGrading k n) (-(Ki : ℤ)) ⟶ F),
      φ.app (pOpen k n (eI i).1)
        (Proj.twistingSheaf.chartGenerator (-(Ki : ℤ))
          (pCoord k n (eI i).1) (pCoord_mem k n (eI i).1) (pOpen k n (eI i).1) le_rfl) =
        (eI i).2.1 :=
    fun i ↦ exists_hom_from_twistingSheaf_of_section k n F (eI i).1 (eI i).2.1
  choose Ki φi hφi using hlift
  let K : ℕ := Finset.univ.sup Ki
  let shift (i : Fin r) :
      Proj.twistingSheaf (projGrading k n) (-(K : ℤ)) ⟶
        Proj.twistingSheaf (projGrading k n) (-(Ki i : ℤ)) :=
    twistingMulHom k n (-(K : ℤ))
      ⟨pCoord k n (eI i).1 ^ (K - Ki i),
        by simpa using SetLike.pow_mem_graded (K - Ki i) (pCoord_mem k n (eI i).1)⟩ ≫
      eqToHom (congrArg (Proj.twistingSheaf (projGrading k n)) (by
        have hle : Ki i ≤ K := Finset.le_sup (f := Ki) (Finset.mem_univ i)
        omega))
  have hshift_gen (i : Fin r) :
      (shift i).app (pOpen k n (eI i).1)
        (Proj.twistingSheaf.chartGenerator (-(K : ℤ))
          (pCoord k n (eI i).1) (pCoord_mem k n (eI i).1) (pOpen k n (eI i).1) le_rfl) =
        Proj.twistingSheaf.chartGenerator (-(Ki i : ℤ))
          (pCoord k n (eI i).1) (pCoord_mem k n (eI i).1) (pOpen k n (eI i).1) le_rfl :=
    shift_chartGenerator_eq k n K (Ki i) (Finset.le_sup (f := Ki) (Finset.mem_univ i)) (eI i).1
  let ψ (i : Fin r) : Proj.twistingSheaf (projGrading k n) (-(K : ℤ)) ⟶ F :=
    shift i ≫ φi i
  let Φ : twistingSumProj k n (-(K : ℤ)) r ⟶ F := twistingSumDescProj k n (-(K : ℤ)) ψ
  refine ⟨K, r, Φ, epi_of_surjective_on_affine_cover Φ (pOpen k n)
    (isAffineOpen_pOpen k n) (iSup_pOpen_eq_top k n) fun α ↦ ?_⟩
  let fL : Γ(twistingSumProj k n (-(K : ℤ)) r, pOpen k n α) →ₗ[Γ(P, pOpen k n α)]
      Γ(F, pOpen k n α) :=
    { toFun := Φ.app (pOpen k n α)
      map_add' := fun a b ↦ map_add (Φ.app (pOpen k n α)).hom a b
      map_smul' := fun r s ↦ Φ.app_smul r s }
  change Function.Surjective fL
  rw [← LinearMap.range_eq_top]
  rw [eq_top_iff, ← hS α, Submodule.span_le]
  intro s hs
  let i : Fin r := eI.symm ⟨α, ⟨s, hs⟩⟩
  have heI : eI i = ⟨α, ⟨s, hs⟩⟩ := eI.apply_symm_apply _
  refine ⟨(twistingSumInlProj k n (-(K : ℤ)) i).app (pOpen k n α)
    (Proj.twistingSheaf.chartGenerator (-(K : ℤ)) (pCoord k n α) (pCoord_mem k n α)
      (pOpen k n α) le_rfl), ?_⟩
  change (twistingSumInlProj k n (-(K : ℤ)) i ≫ Φ).app (pOpen k n α) _ = s
  rw [twistingSumInlProj_comp_desc]
  have hgen : ∀ (p : I), p = eI i →
      (φi i).app (pOpen k n p.1) ((shift i).app (pOpen k n p.1)
        (Proj.twistingSheaf.chartGenerator (-(K : ℤ))
          (pCoord k n p.1) (pCoord_mem k n p.1) (pOpen k n p.1) le_rfl)) = p.2.1 := by
    rintro _ rfl
    rw [hshift_gen i, hφi i]
  exact hgen ⟨α, ⟨s, hs⟩⟩ heI.symm

private theorem twistingSum_heq (m : ℤ) :
    ∀ r : ℕ, HEq (twistingSum k n m r) (twistingSumProj k n m r)
  | 0 => projZero_heq k n
  | r + 1 => by
    have ih := twistingSum_heq m r
    have hAux : ∀ {X : Scheme.{u}} (hX : X = Proj (projGrading k n))
        (L : X.Modules) (hL : HEq L (Proj.twistingSheaf (projGrading k n) m))
        (M : X.Modules) (hM : HEq M (twistingSumProj k n m r)),
        HEq (L ⊞ M) (Proj.twistingSheaf (projGrading k n) m ⊞ twistingSumProj k n m r) := by
      rintro X rfl L hL M hM
      rw [eq_of_heq hL, eq_of_heq hM]
    exact hAux (projScheme_eq k n) (pTwist k n m) (pTwist_heq k n m) (twistingSum k n m r) ih

/-- Elementary Serre's Theorem A on `projScheme k n`: every coherent sheaf is a quotient of some
`𝒪(-K)^r`. -/
private lemma exists_epi_twistingSum (F : (projScheme k n).Modules) [F.IsCoherent] :
    ∃ (K r : ℕ) (Φ : twistingSum k n (-(K : ℤ)) r ⟶ F), Epi Φ := by
  have hAux : ∀ {X : Scheme.{u}} (hX : X = Proj (projGrading k n))
      (T : ℤ → ℕ → X.Modules) (hT : ∀ m r, HEq (T m r) (twistingSumProj k n m r))
      (G : X.Modules) [G.IsCoherent],
      ∃ (K r : ℕ) (Φ : T (-(K : ℤ)) r ⟶ G), Epi Φ := by
    rintro X rfl T hT G _
    obtain ⟨K, r, Φ, _⟩ := exists_epi_twistingSum_proj k n G
    exact ⟨K, r, eqToHom (eq_of_heq (hT (-(K : ℤ)) r)) ≫ Φ, inferInstance⟩
  exact hAux (projScheme_eq k n) (twistingSum k n) (twistingSum_heq k n) F

/-! ### 4. Descending Induction on `q` via the Four-Lemmas -/

private lemma projYonedaPairing_top_injective (F : (projScheme k n).Modules) [F.IsCoherent] :
    Function.Injective (projYonedaPairing k n F (n + 1) le_rfl) := by
  let P := projScheme k n
  let ω := pTwist k n (-(n + 2 : ℤ))
  obtain ⟨K, r, Φ, _⟩ := exists_epi_twistingSum k n F
  let L := twistingSum k n (-(K : ℤ)) r
  have hbijL := projYonedaPairing_twistingSum_bijective k n (-(K : ℤ)) r (n + 1) le_rfl
  have hf_inj : Function.Injective
      (Ext.bilinearCompOfLinear k L F ω 0 (n + 1 - (n + 1)) (n + 1 - (n + 1))
        (zero_add _) (Ext.mk₀ Φ)) := by
    intro α β hαβ
    have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
    have hcomp : ∀ (m : ℕ) (hm : m = 0) (γ₁ γ₂ : Ext.{u} F ω m),
        (Ext.mk₀ Φ).comp γ₁ (zero_add m) = (Ext.mk₀ Φ).comp γ₂ (zero_add m) →
          γ₁ = γ₂ := by
      rintro _ rfl γ₁ γ₂ h
      obtain ⟨g₁, rfl⟩ := (Ext.mk₀_bijective F ω).2 γ₁
      obtain ⟨g₂, rfl⟩ := (Ext.mk₀_bijective F ω).2 γ₂
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at h
      have heq : Φ ≫ g₁ = Φ ≫ g₂ := (Ext.mk₀_bijective L ω).1 h
      rw [cancel_epi Φ |>.mp heq]
    exact hcomp _ hsub α β hαβ
  intro α β hαβ
  apply hf_inj
  apply hbijL.1
  change projYonedaPairing k n L (n + 1) le_rfl ((Ext.mk₀ Φ).comp α (zero_add _)) =
    projYonedaPairing k n L (n + 1) le_rfl ((Ext.mk₀ Φ).comp β (zero_add _))
  rw [projYonedaPairing_precomp, projYonedaPairing_precomp, hαβ]

private lemma exists_twistingSum_shortExact (F : (projScheme k n).Modules) [F.IsCoherent] :
    ∃ (M r : ℕ) (S : ShortComplex (projScheme k n).Modules),
      S.ShortExact ∧ S.X₁.IsCoherent ∧
        S.X₂ = twistingSum k n (-(M : ℤ)) r ∧ S.X₃ = F := by
  obtain ⟨M, r, Φ, _⟩ := exists_epi_twistingSum k n F
  let S : ShortComplex (projScheme k n).Modules :=
    ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition Φ)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel Φ)
  exact ⟨M, r, S, hS,
    Scheme.Modules.isCoherent_X₁_of_shortExact hS inferInstance inferInstance, rfl, rfl⟩

private lemma projYonedaPairing_top_bijective (F : (projScheme k n).Modules) [F.IsCoherent] :
    Function.Bijective (projYonedaPairing k n F (n + 1) le_rfl) := by
  let P := projScheme k n
  let ω := pTwist k n (-(n + 2 : ℤ))
  refine ⟨projYonedaPairing_top_injective k n F, ?_⟩
  obtain ⟨M, r, S, hS, hX1, hX2, hX3⟩ := exists_twistingSum_shortExact k n F
  cases hX3
  have hbijL := projYonedaPairing_twistingSum_bijective k n (-(M : ℤ)) r (n + 1) le_rfl
  rw [← hX2] at hbijL
  have hHtop_surj : Function.Surjective (extPostcomp k n S.g (n + 1)) := by
    intro x
    have _ : Subsingleton (Ext.{u} (structureModule P) S.X₁ (n + 2)) :=
      subsingleton_ext_projScheme_of_card_le k n S.X₁ (n + 2) le_rfl
    exact (ext_covariant_exact₃ k n hS (n + 1) x).mp (Subsingleton.elim _ _)
  let f₁ := Ext.bilinearCompOfLinear k S.X₂ S.X₃ ω 0 (n + 1 - (n + 1)) (n + 1 - (n + 1))
    (zero_add _) (Ext.mk₀ S.g)
  let f₂ := Ext.bilinearCompOfLinear k S.X₁ S.X₂ ω 0 (n + 1 - (n + 1)) (n + 1 - (n + 1))
    (zero_add _) (Ext.mk₀ S.f)
  let g₁ := (extPostcomp k n S.g (n + 1)).dualMap
  let g₂ := (extPostcomp k n S.f (n + 1)).dualMap
  have hc₁ : g₁.comp (projYonedaPairing k n S.X₃ (n + 1) le_rfl) =
      (projYonedaPairing k n S.X₂ (n + 1) le_rfl).comp f₁ := by
    ext α x
    exact (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.g (n + 1) le_rfl α)).symm
  have hc₂ : g₂.comp (projYonedaPairing k n S.X₂ (n + 1) le_rfl) =
      (projYonedaPairing k n S.X₁ (n + 1) le_rfl).comp f₂ := by
    ext α x
    exact (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.f (n + 1) le_rfl α)).symm
  exact LinearMap.surjective_of_surjective_of_injective_of_left_exact f₁ f₂ g₁ g₂
    (projYonedaPairing k n S.X₃ (n + 1) le_rfl)
    (projYonedaPairing k n S.X₂ (n + 1) le_rfl)
    (projYonedaPairing k n S.X₁ (n + 1) le_rfl)
    hc₁ hc₂
    (ext_precomp_linear_exact₂ k n hS ω (n + 1 - (n + 1)))
    (exact_dualMap_of_exact (ext_covariant_exact₂ k n hS (n + 1)))
    hbijL.2
    (projYonedaPairing_top_injective k n S.X₁)
    (dualMap_injective_of_surjective hHtop_surj)

private lemma projYonedaPairing_step_injective (q : ℕ) (hq : q < n + 1)
    (ih : ∀ (G : (projScheme k n).Modules) [G.IsCoherent],
      Function.Bijective (projYonedaPairing k n G (q + 1) hq))
    (F : (projScheme k n).Modules) [F.IsCoherent] :
    Function.Injective (projYonedaPairing k n F q (Nat.le_of_lt hq)) := by
  let ω := pTwist k n (-(n + 2 : ℤ))
  obtain ⟨M, r, S, hS, hX1, hX2, hX3⟩ := exists_twistingSum_shortExact k n F
  cases hX3
  have _ : S.X₂.IsCoherent := hX2 ▸ inferInstance
  have hbijL := projYonedaPairing_twistingSum_bijective k n (-(M : ℤ)) r q (Nat.le_of_lt hq)
  rw [← hX2] at hbijL
  let d₁ := n + 1 - (q + 1)
  let d₂ := n + 1 - q
  have hdd : 1 + d₁ = d₂ := by dsimp [d₁, d₂]; omega
  let f₁ := Ext.bilinearCompOfLinear k S.X₁ S.X₂ ω 0 d₁ d₁
    (zero_add d₁) (Ext.mk₀ S.f)
  let f₂ := Ext.bilinearCompOfLinear k S.X₃ S.X₁ ω 1 d₁ d₂ hdd hS.extClass
  let f₃ := Ext.bilinearCompOfLinear k S.X₂ S.X₃ ω 0 d₂ d₂
    (zero_add d₂) (Ext.mk₀ S.g)
  let g₁ := (extPostcomp k n S.f (q + 1)).dualMap
  let g₂ := (extConnecting k n hS q).dualMap
  let g₃ := (extPostcomp k n S.g q).dualMap
  have hc₁ : g₁.comp (projYonedaPairing k n S.X₂ (q + 1) hq) =
      (projYonedaPairing k n S.X₁ (q + 1) hq).comp f₁ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.f (q + 1) hq α)).symm
  have hc₂ : g₂.comp (projYonedaPairing k n S.X₁ (q + 1) hq) =
      (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq)).comp f₂ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_connecting k n hS q hq α)).symm
  have hc₃ : g₃.comp (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq)) =
      (projYonedaPairing k n S.X₂ q (Nat.le_of_lt hq)).comp f₃ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.g q (Nat.le_of_lt hq) α)).symm
  exact LinearMap.injective_of_surjective_of_injective_of_injective f₁ f₂ f₃ g₁ g₂ g₃
    (projYonedaPairing k n S.X₂ (q + 1) hq) (projYonedaPairing k n S.X₁ (q + 1) hq)
    (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq))
    (projYonedaPairing k n S.X₂ q (Nat.le_of_lt hq)) hc₁ hc₂ hc₃
    (ext_precomp_linear_exact₁ k n hS ω d₁ d₂ hdd)
    (ext_precomp_linear_exact₃ k n hS ω d₁ d₂ hdd)
    (exact_dualMap_of_exact (ext_covariant_exact₁ k n hS q)) (ih S.X₂).2 (ih S.X₁).1 hbijL.1

private lemma projYonedaPairing_step_bijective (q : ℕ) (hq : q < n + 1)
    (ih : ∀ (G : (projScheme k n).Modules) [G.IsCoherent],
      Function.Bijective (projYonedaPairing k n G (q + 1) hq))
    (F : (projScheme k n).Modules) [F.IsCoherent] :
    Function.Bijective (projYonedaPairing k n F q (Nat.le_of_lt hq)) := by
  let ω := pTwist k n (-(n + 2 : ℤ))
  refine ⟨projYonedaPairing_step_injective k n q hq ih F, ?_⟩
  obtain ⟨M, r, S, hS, hX1, hX2, hX3⟩ := exists_twistingSum_shortExact k n F
  cases hX3
  let L := S.X₂
  have hbijL := projYonedaPairing_twistingSum_bijective k n (-(M : ℤ)) r q (Nat.le_of_lt hq)
  rw [← hX2] at hbijL
  let d₁ := n + 1 - (q + 1); let d₂ := n + 1 - q
  have hdd : 1 + d₁ = d₂ := by dsimp [d₁, d₂]; omega
  let f₁ := Ext.bilinearCompOfLinear k S.X₃ S.X₁ ω 1 d₁ d₂ hdd hS.extClass
  let f₂ := Ext.bilinearCompOfLinear k L S.X₃ ω 0 d₂ d₂ (zero_add d₂) (Ext.mk₀ S.g)
  let f₃ := Ext.bilinearCompOfLinear k S.X₁ L ω 0 d₂ d₂ (zero_add d₂) (Ext.mk₀ S.f)
  let g₁ := (extConnecting k n hS q).dualMap
  let g₂ := (extPostcomp k n S.g q).dualMap
  let g₃ := (extPostcomp k n S.f q).dualMap
  have hc₁ : g₁.comp (projYonedaPairing k n S.X₁ (q + 1) hq) =
      (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq)).comp f₁ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_connecting k n hS q hq α)).symm
  have hc₂ : g₂.comp (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq)) =
      (projYonedaPairing k n L q (Nat.le_of_lt hq)).comp f₂ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.g q (Nat.le_of_lt hq) α)).symm
  have hc₃ : g₃.comp (projYonedaPairing k n L q (Nat.le_of_lt hq)) =
      (projYonedaPairing k n S.X₁ q (Nat.le_of_lt hq)).comp f₃ :=
    LinearMap.ext fun α ↦ LinearMap.ext fun x ↦
      (congrArg (fun ψ ↦ ψ x) (projYonedaPairing_precomp k n S.f q (Nat.le_of_lt hq) α)).symm
  exact LinearMap.surjective_of_surjective_of_surjective_of_injective f₁ f₂ f₃ g₁ g₂ g₃
    (projYonedaPairing k n S.X₁ (q + 1) hq) (projYonedaPairing k n S.X₃ q (Nat.le_of_lt hq))
    (projYonedaPairing k n L q (Nat.le_of_lt hq))
    (projYonedaPairing k n S.X₁ q (Nat.le_of_lt hq)) hc₁ hc₂ hc₃
    (ext_precomp_linear_exact₂ k n hS ω d₂)
    (exact_dualMap_of_exact (ext_covariant_exact₃ k n hS q))
    (exact_dualMap_of_exact (ext_covariant_exact₂ k n hS q))
    (ih S.X₁).2 hbijL.2 (projYonedaPairing_step_injective k n q hq ih S.X₁)

private lemma projYonedaPairing_bijective_aux (t : ℕ) :
    ∀ (q : ℕ) (hq : q ≤ n + 1), n + 1 - q = t →
      ∀ (F : (projScheme k n).Modules) [F.IsCoherent],
        Function.Bijective (projYonedaPairing k n F q hq) := by
  induction t with
  | zero =>
    intro q hq ht F _
    obtain rfl : q = n + 1 := by omega
    exact projYonedaPairing_top_bijective k n F
  | succ t ih =>
    intro q hq ht F _
    have hqlt : q < n + 1 := by omega
    exact projYonedaPairing_step_bijective k n q hqlt
      (fun G _ ↦ ih (q + 1) hqlt (by omega) G) F

/-- Projective Serre duality for coherent sheaves on `ℙ^{n+1}_k` (Hartshorne Theorem III.7.1):
for every coherent `𝒪_P`-module `F` and every `q ≤ n + 1`, the canonical Yoneda pairing induces
a `k`-linear isomorphism
`Ext^{n+1-q}_P(F, 𝒪(-(n+2))) ≃ₗ[k] Module.Dual k (Ext^q_P(𝒪_P, F))`. -/
def projSerreDualityExtEquiv (F : (projScheme k n).Modules) [F.IsCoherent]
    (q : ℕ) (hq : q ≤ n + 1) :
    Ext.{u} F (pTwist k n (-(n + 2 : ℤ))) (n + 1 - q) ≃ₗ[k]
      Module.Dual k (Ext.{u} (structureModule (projScheme k n)) F q) :=
  LinearEquiv.ofBijective (projYonedaPairing k n F q hq)
    (projYonedaPairing_bijective_aux k n (n + 1 - q) q hq rfl F)

private lemma finite_of_exact_linearMap {A B C : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hfg : Function.Exact f g)
    [Module.Finite k A] [Module.Finite k C] : Module.Finite k B := by
  have hex : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]; exact hfg
  exact Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict g)

private lemma finite_ext_twistingSum (m : ℤ) (r q : ℕ) :
    Module.Finite k (Ext.{u} (structureModule (projScheme k n)) (twistingSum k n m r) q) := by
  induction r with
  | zero =>
    have _ : Subsingleton (Ext.{u} (structureModule (projScheme k n)) (twistingSum k n m 0) q) :=
      ⟨fun a b ↦ by
        have h01 : (0 : twistingSum k n m 0 ⟶ twistingSum k n m 0) = 𝟙 _ :=
          (Limits.isZero_zero _).eq_of_src _ _
        rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, ← h01, Ext.mk₀_zero,
          Ext.comp_zero, Ext.comp_zero]⟩
    exact Module.Finite.of_surjective (0 : k →ₗ[k] _) fun x ↦ ⟨0, Subsingleton.elim 0 x⟩
  | succ r ih =>
    let A := pTwist k n m; let B := twistingSum k n m r
    let S : ShortComplex (projScheme k n).Modules :=
      ShortComplex.mk (biprod.inl (X := A) (Y := B)) (biprod.snd (X := A) (Y := B)) biprod.inl_snd
    have hS : S.ShortExact := ShortComplex.Splitting.shortExact
      { r := biprod.fst (X := A) (Y := B), s := biprod.inr (X := A) (Y := B),
        f_r := biprod.inl_fst, s_g := biprod.inr_snd, id := biprod.total }
    have _ := (pTwistExtFacts k n m).2.2.2.1 q
    exact finite_of_exact_linearMap k (extPostcomp k n S.f q) (extPostcomp k n S.g q)
      (ext_covariant_exact₂ k n hS q)

/-- **Serre finiteness on `ℙ^{n+1}_k`**: for every coherent sheaf `F` on `projScheme k n` and
every degree `q`, `Ext^q_P(𝒪_P, F)` is finite-dimensional over `k`. -/
theorem finite_ext_projScheme (F : (projScheme k n).Modules) [F.IsCoherent] (q : ℕ) :
    Module.Finite k (Ext.{u} (structureModule (projScheme k n)) F q) := by
  suffices ∀ (t q : ℕ), n + 2 - q = t → ∀ (G : (projScheme k n).Modules) [G.IsCoherent],
      Module.Finite k (Ext.{u} (structureModule (projScheme k n)) G q) from
    this (n + 2 - q) q rfl F
  intro t; induction t with
  | zero =>
    intro q hq G _
    have _ := subsingleton_ext_projScheme_of_card_le k n G q (by omega)
    exact Module.Finite.of_surjective (0 : k →ₗ[k] _) fun x ↦ ⟨0, Subsingleton.elim 0 x⟩
  | succ t ih =>
    intro q hq G _
    obtain ⟨M, r, S, hS, _, hX₂, hX₃⟩ := exists_twistingSum_shortExact k n G
    have _ : Module.Finite k (Ext.{u} (structureModule (projScheme k n)) S.X₂ q) := by
      rw [hX₂]; exact finite_ext_twistingSum k n (-(M : ℤ)) r q
    have _ := ih (q + 1) (by omega) S.X₁
    rw [← hX₃]
    exact finite_of_exact_linearMap k (extPostcomp k n S.g q) (extConnecting k n hS q)
      (ext_covariant_exact₃ k n hS q)

end ProjectiveExtDuality

end AlgebraicGeometry.SerreDualityProof

end
