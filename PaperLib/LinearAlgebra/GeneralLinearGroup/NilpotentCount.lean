module

public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Fitting Decompositions, Fine–Herstein Nilpotent Enumeration, and Fixed-Rank Matrix Orbits

Over any field $F$ and finite-dimensional $F$-vector space $V$ of dimension $n = \dim_F V$, every
endomorphism $f \in \mathrm{End}_F(V)$ splits $V$ canonically as $V = \ker(f^n) \oplus
\mathrm{im}(f^n)$ into an $f$-invariant nilpotent endomorphism on $\ker(f^n)$ and an $f$-invariant
linear automorphism on $\mathrm{im}(f^n)$. Over a finite field $F$ of cardinality $q$, combining
this Fitting bijection with complementary subspace pair enumeration and telescoping via
$|\mathrm{GL}_{m + 1}(F)| = (q^{m + 1} - 1) q^m |\mathrm{GL}_m(F)|$ proves the Fine–Herstein
theorem (1958): there are $q^{n^2 - n}$ nilpotent endomorphisms of $V$ and $q^{n^2 - n}$ nilpotent
$n \times n$ matrices over $F$. Using `Matrix.rankNormalForm` and `QAnalogue.polyQBinom`, we then
establish the block centralizer stabilizer of `Matrix.rankNormalForm F m n r`, the orbit-stabilizer
count and universal integer polynomial `Matrix.rankOrbitPoly` for rank-$r$ rectangular matrices, and
the count $q^{m n - r}$ of rectangular matrices $N$ with `Matrix.rankNormalForm F m n r * N`
nilpotent.

## Main declarations

* Fitting decomposition (`Module.End`): `Module.End.isCompl_ker_pow_finrank_range_pow_finrank`,
  `Module.End.fittingKerRestrict`, `Module.End.fittingKerRestrict_pow_finrank_eq_zero`,
  `Module.End.isNilpotent_fittingKerRestrict`, `Module.End.fittingRangeEquiv`,
  `Module.End.fittingEquiv`, `Module.End.fittingEquiv_apply`, `Module.End.fittingEquiv_symm_apply`.
* General linear order and Fine–Herstein theorem: `Matrix.glOrder`, `Matrix.glOrder_def`,
  `Matrix.glOrder_zero`, `Matrix.glOrder_succ`, `Matrix.glOrder_pos`,
  `Matrix.natCard_GL_eq_glOrder`, `Submodule.natCard_isCompl_and_finrank_eq`,
  `Module.End.natCard_isNilpotent`, `Matrix.natCard_isNilpotent`.
* Fixed-rank stabilizers, orbits, nilpotent products, and polynomiality:
  `Matrix.rankNormalForm_stabilizer_iff_blocks`, `Matrix.rankNormalFormStabilizerEquiv`,
  `Matrix.rankNormalFormStabilizerEquiv_apply`,
  `Matrix.coe_fst_rankNormalFormStabilizerEquiv_symm_apply`,
  `Matrix.coe_snd_rankNormalFormStabilizerEquiv_symm_apply`,
  `Matrix.natCard_rankNormalFormStabilizer`, `Matrix.rankNormalFormStabilizer_card_pos`,
  `Matrix.natCard_rank_eq_mul_stabilizer`, `Matrix.cast_natCard_rank_eq_div`,
  `Matrix.natCard_isNilpotent_rankNormalForm_mul`, `Matrix.rankOrbitPoly`,
  `Matrix.rankOrbitPoly_def`, `Matrix.cast_eval_rankOrbitPoly_eq_natCard_rank`,
  `Matrix.eval_rankOrbitPoly_eq_natCard_rank`.
* Finite-field benchmarks: `Matrix.natCard_isNilpotent_fin_two_zmod_two`,
  `Matrix.natCard_isNilpotent_fin_three_zmod_two`, `Matrix.eval_rankOrbitPoly_two_two_one`,
  `Matrix.natCard_rank_eq_one_fin_two_zmod_two`,
  `Matrix.natCard_isNilpotent_rankNormalForm_mul_two_three_one_zmod_two`.
-/

public section

section FittingDecomposition

namespace Module.End

section Unrestricted

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma mapsTo_ker_pow (f : Module.End F V) (k : ℕ) :
    ∀ x ∈ LinearMap.ker (f ^ k), f x ∈ LinearMap.ker (f ^ k) := fun x hx ↦ by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]

private lemma mapsTo_range_pow (f : Module.End F V) (k : ℕ) :
    ∀ x ∈ LinearMap.range (f ^ k), f x ∈ LinearMap.range (f ^ k) := fun _ hx ↦ by
  rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
  exact LinearMap.mem_range.mpr
    ⟨f y, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩

/-- The restriction of $f \in \mathrm{End}_F(V)$ to its Fitting kernel $\ker(f^{\dim_F V})$. -/
noncomputable def fittingKerRestrict (f : Module.End F V) :
    Module.End F (LinearMap.ker (f ^ Module.finrank F V)) :=
  f.restrict (mapsTo_ker_pow f (Module.finrank F V))

@[simp, grind =]
theorem coe_fittingKerRestrict_apply (f : Module.End F V)
    (x : LinearMap.ker (f ^ Module.finrank F V)) :
    (f.fittingKerRestrict x : V) = f x := by rfl

private lemma coe_fittingKerRestrict_pow_apply (f : Module.End F V) (k : ℕ)
    (x : LinearMap.ker (f ^ Module.finrank F V)) :
    ((f.fittingKerRestrict ^ k) x : V) = (f ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_fittingKerRestrict_apply, ih]

/-- The $\dim_F V$-th power of `Module.End.fittingKerRestrict` vanishes. -/
theorem fittingKerRestrict_pow_finrank_eq_zero (f : Module.End F V) :
    f.fittingKerRestrict ^ Module.finrank F V = 0 := by
  ext x
  rw [LinearMap.zero_apply, Submodule.coe_zero, coe_fittingKerRestrict_pow_apply]
  exact LinearMap.mem_ker.mp x.2

/-- The restriction `Module.End.fittingKerRestrict` of $f$ to $\ker(f^{\dim_F V})$ is nilpotent. -/
theorem isNilpotent_fittingKerRestrict (f : Module.End F V) :
    IsNilpotent f.fittingKerRestrict :=
  ⟨Module.finrank F V, f.fittingKerRestrict_pow_finrank_eq_zero⟩

private lemma fittingSigma_ext {K' R' K R : Submodule F V} {hc' : IsCompl K' R'} {hc : IsCompl K R}
    {f₀' : Module.End F K'} {hnil' : IsNilpotent f₀'} {f₀ : Module.End F K} {hnil : IsNilpotent f₀}
    {f₁' : R' ≃ₗ[F] R'} {f₁ : R ≃ₗ[F] R} (hK : K' = K) (hR : R' = R)
    (hf₀ : ∀ x : K', (f₀' x : V) = (f₀ ⟨x.1, hK.le x.2⟩ : V))
    (hf₁ : ∀ y : R', (f₁' y : V) = (f₁ ⟨y.1, hR.le y.2⟩ : V)) :
    (⟨⟨(K', R'), hc'⟩, ⟨f₀', hnil'⟩, f₁'⟩ :
        (p : {p : Submodule F V × Submodule F V // IsCompl p.1 p.2}) ×
          {g₀ : Module.End F p.1.1 // IsNilpotent g₀} × (p.1.2 ≃ₗ[F] p.1.2)) =
      ⟨⟨(K, R), hc⟩, ⟨f₀, hnil⟩, f₁⟩ := by
  subst hK; subst hR; obtain rfl : hc' = hc := Subsingleton.elim _ _
  congr 1; ext1
  · exact Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext (hf₀ x))
  · exact LinearEquiv.ext fun y ↦ Subtype.ext (hf₁ y)

private lemma conj_prodMap_pow {K R : Submodule F V} (hc : IsCompl K R)
    (f₀ : Module.End F K) (f₁ : R ≃ₗ[F] R) (m : ℕ) :
    ((Submodule.prodEquivOfIsCompl K R hc).conj (f₀.prodMap f₁.toLinearMap)) ^ m =
      (Submodule.prodEquivOfIsCompl K R hc).conj ((f₀ ^ m).prodMap ((f₁ ^ m).toLinearMap)) := by
  let e := Submodule.prodEquivOfIsCompl K R hc
  induction m with
  | zero => ext v; exact (e.apply_symm_apply v).symm
  | succ m ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext v; simp [LinearEquiv.conj_apply]

end Unrestricted

section FiniteDimensional

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma pow_eq_zero_of_isNilpotent_of_finrank_le {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] {g : Module.End F U} (hg : IsNilpotent g) {k : ℕ}
    (hk : Module.finrank F U ≤ k) : g ^ k = 0 := by
  obtain ⟨m, hm⟩ := hg
  have hker : LinearMap.ker (g ^ m) = ⊤ := by rw [hm, LinearMap.ker_zero]
  have htop : LinearMap.ker (g ^ Module.finrank F U) = ⊤ :=
    top_unique (hker ▸ Module.End.ker_pow_le_ker_pow_finrank g m)
  rw [← Nat.add_sub_cancel' hk, pow_add, LinearMap.ker_eq_top.mp htop, zero_mul]

/-- Over a field $F$, for every endomorphism $f$ of a finite-dimensional $F$-vector space $V$ of
dimension $n = \dim_F V$, the generalized kernel $\ker(f^n)$ and stable image $\mathrm{im}(f^n)$
are complementary subspaces of $V$. -/
theorem isCompl_ker_pow_finrank_range_pow_finrank (f : Module.End F V) :
    IsCompl (LinearMap.ker (f ^ Module.finrank F V))
      (LinearMap.range (f ^ Module.finrank F V)) := by
  set n := Module.finrank F V
  have hdisj : Disjoint (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
    rw [Submodule.disjoint_def]; rintro x hx ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (n + n)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hx
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_add_left n n)] at hy
    exact LinearMap.mem_ker.mp hy
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have hrn := LinearMap.finrank_range_add_finrank_ker (f ^ n)
  exact Submodule.eq_top_of_finrank_eq (by omega)

private lemma bijective_restrict_range_pow_finrank (f : Module.End F V) :
    Function.Bijective (f.restrict (mapsTo_range_pow f (Module.finrank F V))) := by
  have hinj : Function.Injective (f.restrict (mapsTo_range_pow f (Module.finrank F V))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hxR⟩ hx
    rcases LinearMap.mem_range.mp hxR with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (Module.finrank F V + 1)) := by
      rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_succ _)] at hy
    exact Subtype.ext (LinearMap.mem_ker.mp hy)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The restriction of $f \in \mathrm{End}_F(V)$ to its Fitting range $\mathrm{im}(f^{\dim_F V})$
as an $F$-linear automorphism. -/
noncomputable def fittingRangeEquiv (f : Module.End F V) :
    LinearMap.range (f ^ Module.finrank F V) ≃ₗ[F] LinearMap.range (f ^ Module.finrank F V) :=
  LinearEquiv.ofBijective (f.restrict (mapsTo_range_pow f (Module.finrank F V)))
    (bijective_restrict_range_pow_finrank f)

@[simp, grind =]
theorem coe_fittingRangeEquiv_apply (f : Module.End F V)
    (x : LinearMap.range (f ^ Module.finrank F V)) :
    (f.fittingRangeEquiv x : V) = f x := by rfl

variable (F V) in
/-- The explicit Fitting decomposition equivalence between $\mathrm{End}_F(V)$ and triples
consisting of a pair of complementary subspaces $(W_1, W_2)$ of $V$, a nilpotent endomorphism on
$W_1$, and an $F$-linear automorphism of $W_2$. -/
noncomputable def fittingEquiv :
    Module.End F V ≃
      (p : {p : Submodule F V × Submodule F V // IsCompl p.1 p.2}) ×
        {f₀ : Module.End F p.1.1 // IsNilpotent f₀} × (p.1.2 ≃ₗ[F] p.1.2) where
  toFun f :=
    ⟨⟨(LinearMap.ker (f ^ Module.finrank F V), LinearMap.range (f ^ Module.finrank F V)),
        f.isCompl_ker_pow_finrank_range_pow_finrank⟩,
      ⟨f.fittingKerRestrict, f.isNilpotent_fittingKerRestrict⟩, f.fittingRangeEquiv⟩
  invFun d :=
    (Submodule.prodEquivOfIsCompl d.1.1.1 d.1.1.2 d.1.2).conj (d.2.1.1.prodMap d.2.2.toLinearMap)
  left_inv f := by
    let e := Submodule.prodEquivOfIsCompl (LinearMap.ker (f ^ Module.finrank F V))
      (LinearMap.range (f ^ Module.finrank F V)) f.isCompl_ker_pow_finrank_range_pow_finrank
    ext v; have hv : ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := e.apply_symm_apply v
    calc
      (e.conj (f.fittingKerRestrict.prodMap f.fittingRangeEquiv.toLinearMap)) v
        = f ((e.symm v).1 : V) + f ((e.symm v).2 : V) := by simp [e, LinearEquiv.conj_apply]
      _ = f v := by rw [← map_add, hv]
  right_inv d := by
    rcases d with ⟨⟨⟨K, R⟩, (hc : IsCompl K R)⟩, ⟨(f₀ : Module.End F K), hnil⟩, (f₁ : R ≃ₗ[F] R)⟩
    set n := Module.finrank F V
    let e := Submodule.prodEquivOfIsCompl K R hc
    set f : Module.End F V := e.conj (f₀.prodMap f₁.toLinearMap)
    have hf₀_pow : f₀ ^ n = 0 :=
      pow_eq_zero_of_isNilpotent_of_finrank_le hnil (Submodule.finrank_le K)
    have hfn_apply : ∀ v : V, (f ^ n) v = ((f₁ ^ n) (e.symm v).2 : V) := fun v ↦ by
      have hpow := conj_prodMap_pow hc f₀ f₁ n
      rw [hf₀_pow] at hpow
      change ((e.conj (f₀.prodMap f₁.toLinearMap)) ^ n) v = _
      rw [hpow]; simp [e, LinearEquiv.conj_apply]
    have hK : LinearMap.ker (f ^ n) = K := by
      ext v; rw [LinearMap.mem_ker, hfn_apply, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
      exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K R hc
    have hR : LinearMap.range (f ^ n) = R := by
      ext v; rw [LinearMap.mem_range]
      refine ⟨by rintro ⟨u, rfl⟩; rw [hfn_apply]; exact ((f₁ ^ n) (e.symm u).2).2, fun hv ↦ ?_⟩
      let r : R := (f₁ ^ n).symm ⟨v, hv⟩
      exact ⟨(r : V), by
        rw [hfn_apply, Submodule.prodEquivOfIsCompl_symm_apply_right K R hc r]; simp [r]⟩
    have hf_left : ∀ k : K, f (k : V) = (f₀ k : V) := fun k ↦ by
      change e ((f₀.prodMap f₁.toLinearMap) (e.symm (k : V))) = (f₀ k : V)
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left K R hc k]; simp [e]
    have hf_right : ∀ r : R, f (r : V) = (f₁ r : V) := fun r ↦ by
      change e ((f₀.prodMap f₁.toLinearMap) (e.symm (r : V))) = (f₁ r : V)
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right K R hc r]; simp [e]
    exact fittingSigma_ext hK hR
      (fun x ↦ hf_left ⟨x.1, hK.le x.2⟩) (fun y ↦ hf_right ⟨y.1, hR.le y.2⟩)

@[simp]
theorem fittingEquiv_apply (f : Module.End F V) :
    fittingEquiv F V f =
      ⟨⟨(LinearMap.ker (f ^ Module.finrank F V), LinearMap.range (f ^ Module.finrank F V)),
          f.isCompl_ker_pow_finrank_range_pow_finrank⟩,
        ⟨f.fittingKerRestrict, f.isNilpotent_fittingKerRestrict⟩, f.fittingRangeEquiv⟩ := by rfl

@[simp]
theorem fittingEquiv_symm_apply
    (d : (p : {p : Submodule F V × Submodule F V // IsCompl p.1 p.2}) ×
      {f₀ : Module.End F p.1.1 // IsNilpotent f₀} × (p.1.2 ≃ₗ[F] p.1.2))
    (v : V) :
    (fittingEquiv F V).symm d v =
      (d.2.1.1 (d.1.1.1.projectionOnto d.1.1.2 d.1.2 v) : V) +
        (d.2.2 (d.1.1.2.projectionOnto d.1.1.1 d.1.2.symm v) : V) := by
  simp [fittingEquiv]

end FiniteDimensional

end Module.End

end FittingDecomposition

section NilpotentCount

namespace Matrix

/-- The order formula $\prod_{i=0}^{n-1} (q^n - q^i)$ for $\mathrm{GL}_n(\mathbb{F}_q)$. -/
def glOrder (q n : ℕ) : ℕ := ∏ i : Fin n, (q ^ n - q ^ (i : ℕ))

/-- Definitional unfolding of `Matrix.glOrder`. -/
theorem glOrder_def (q n : ℕ) : glOrder q n = ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by rfl

@[simp, grind =]
theorem glOrder_zero (q : ℕ) : glOrder q 0 = 1 := by simp [glOrder_def]

/-- Multiplicative step recurrence
`glOrder q (n + 1) = (q ^ (n + 1) - 1) * q ^ n * glOrder q n`. -/
theorem glOrder_succ (q n : ℕ) :
    glOrder q (n + 1) = (q ^ (n + 1) - 1) * q ^ n * glOrder q n := by
  rw [glOrder_def, glOrder_def, Fin.prod_univ_succ, Fin.val_zero, pow_zero]
  have hprod : ∏ i : Fin n, (q ^ (n + 1) - q ^ (i.succ : ℕ)) =
      q ^ n * ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    calc
      ∏ i : Fin n, (q ^ (n + 1) - q ^ (i.succ : ℕ))
        = ∏ i : Fin n, (q * (q ^ n - q ^ (i : ℕ))) := Finset.prod_congr rfl fun i _ ↦ by
          rw [Fin.val_succ, pow_succ', pow_succ', Nat.mul_sub_left_distrib]
      _ = (∏ _i : Fin n, q) * ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := Finset.prod_mul_distrib
      _ = q ^ n * ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by simp
  rw [hprod, mul_assoc]

/-- For every integer $q \ge 2$ and $n \in \mathbb{N}$, `Matrix.glOrder q n` is strictly
positive. -/
theorem glOrder_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < glOrder q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [glOrder_succ]
    have h1 : 1 < q ^ (n + 1) :=
      lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (Nat.succ_ne_zero n) q)
    exact Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h1) (Nat.pow_pos (by omega))) ih

/-- Over a finite field $F$, $|\mathrm{GL}_n(F)|$ equals `Matrix.glOrder (Fintype.card F) n`. -/
theorem natCard_GL_eq_glOrder {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) = Matrix.glOrder (Fintype.card F) n :=
  Matrix.card_GL_field n

end Matrix

private lemma natCard_linearEquiv_self_eq_glOrder {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    Nat.card (W ≃ₗ[F] W) = Matrix.glOrder (Fintype.card F) (Module.finrank F W) := by
  let eGL : (W ≃ₗ[F] W) ≃* Matrix.GeneralLinearGroup (Fin (Module.finrank F W)) F :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F W).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Module.finBasis F W)).toMulEquiv)
  rw [Nat.card_congr eGL.toEquiv, Matrix.natCard_GL_eq_glOrder]

private lemma natCard_linearEquiv_fun_eq_glOrder {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {d : ℕ} (hd : Module.finrank F W = d) :
    Nat.card ((Fin d → F) ≃ₗ[F] W) = Matrix.glOrder (Fintype.card F) d := by
  let eW : (Fin d → F) ≃ₗ[F] W := ((Module.finBasis F W).reindex (finCongr hd)).equivFun.symm
  let eAut : ((Fin d → F) ≃ₗ[F] W) ≃ ((Fin d → F) ≃ₗ[F] (Fin d → F)) :=
    { toFun := fun φ ↦ φ.trans eW.symm, invFun := fun ψ ↦ ψ.trans eW
      left_inv := fun φ ↦ by ext x; simp, right_inv := fun ψ ↦ by ext x; simp }
  rw [Nat.card_congr eAut, natCard_linearEquiv_self_eq_glOrder, Module.finrank_fin_fun]

private lemma complSigma_ext {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {k n : ℕ}
    {W₁' W₂' W₁ W₂ : Submodule F V} {h' : IsCompl W₁' W₂' ∧ Module.finrank F W₁' = k}
    {h : IsCompl W₁ W₂ ∧ Module.finrank F W₁ = k}
    {e₁' : (Fin k → F) ≃ₗ[F] W₁'} {e₁ : (Fin k → F) ≃ₗ[F] W₁}
    {e₂' : (Fin (n - k) → F) ≃ₗ[F] W₂'} {e₂ : (Fin (n - k) → F) ≃ₗ[F] W₂}
    (h1 : W₁' = W₁) (h2 : W₂' = W₂)
    (he₁ : ∀ u : Fin k → F, (e₁' u : V) = (e₁ u : V))
    (he₂ : ∀ v : Fin (n - k) → F, (e₂' v : V) = (e₂ v : V)) :
    (⟨⟨(W₁', W₂'), h'⟩, e₁', e₂'⟩ :
        (p : {p : Submodule F V × Submodule F V // IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k}) ×
          ((Fin k → F) ≃ₗ[F] p.1.1) × ((Fin (n - k) → F) ≃ₗ[F] p.1.2)) =
      ⟨⟨(W₁, W₂), h⟩, e₁, e₂⟩ := by
  subst h1; subst h2; obtain rfl : h' = h := Subsingleton.elim _ _
  congr 1; ext1
  · exact LinearEquiv.ext fun u ↦ Subtype.ext (he₁ u)
  · exact LinearEquiv.ext fun v ↦ Subtype.ext (he₂ v)

private noncomputable def isComplFinrankEquivLinearEquiv {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {k : ℕ} :
    ((p : {p : Submodule F V × Submodule F V // IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k}) ×
        ((Fin k → F) ≃ₗ[F] p.1.1) × ((Fin (Module.finrank F V - k) → F) ≃ₗ[F] p.1.2)) ≃
      (((Fin k → F) × (Fin (Module.finrank F V - k) → F)) ≃ₗ[F] V) where
  toFun d := (d.2.1.prodCongr d.2.2).trans (Submodule.prodEquivOfIsCompl d.1.1.1 d.1.1.2 d.1.2.1)
  invFun φ := by
    let f₁ := φ.toLinearMap.comp (LinearMap.inl F (Fin k → F) (Fin (Module.finrank F V - k) → F))
    let f₂ := φ.toLinearMap.comp (LinearMap.inr F (Fin k → F) (Fin (Module.finrank F V - k) → F))
    let e₁ := LinearEquiv.ofInjective f₁ (φ.injective.comp fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    let e₂ := LinearEquiv.ofInjective f₂ (φ.injective.comp fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    have hc : IsCompl (LinearMap.range f₁) (LinearMap.range f₂) := by
      refine ⟨?_, codisjoint_iff.mpr ?_⟩
      · rw [Submodule.disjoint_def]; rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        simp [f₁, show u = 0 from congrArg Prod.fst (φ.injective hv.symm)]
      · rw [Submodule.eq_top_iff']; intro x; obtain ⟨⟨u, v⟩, rfl⟩ := φ.surjective x
        rw [show φ (u, v) = f₁ u + f₂ v by simpa [f₁, f₂] using map_add φ (u, 0) (0, v)]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self f₁ u) (LinearMap.mem_range_self f₂ v)
    exact ⟨⟨(LinearMap.range f₁, LinearMap.range f₂), hc,
      by rw [← e₁.finrank_eq, Module.finrank_fin_fun]⟩, e₁, e₂⟩
  left_inv d := by
    rcases d with ⟨⟨⟨W₁, W₂⟩, hc, hdim⟩, e₁, e₂⟩
    set φ := (e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl W₁ W₂ hc)
    let f₁ := φ.toLinearMap.comp (LinearMap.inl F (Fin k → F) (Fin (Module.finrank F V - k) → F))
    let f₂ := φ.toLinearMap.comp (LinearMap.inr F (Fin k → F) (Fin (Module.finrank F V - k) → F))
    have h1 : LinearMap.range f₁ = W₁ := by
      ext x
      simp only [LinearMap.mem_range, f₁, φ, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.inl_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact ⟨by rintro ⟨u, rfl⟩; exact (e₁ u).2, fun hx ↦ ⟨e₁.symm ⟨x, hx⟩, by simp⟩⟩
    have h2 : LinearMap.range f₂ = W₂ := by
      ext x
      simp only [LinearMap.mem_range, f₂, φ, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.inr_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, zero_add]
      exact ⟨by rintro ⟨v, rfl⟩; exact (e₂ v).2, fun hx ↦ ⟨e₂.symm ⟨x, hx⟩, by simp⟩⟩
    exact complSigma_ext h1 h2 (fun u ↦ by simp) (fun v ↦ by simp)
  right_inv φ := by ext ⟨u, v⟩; change φ (u, 0) + φ (0, v) = φ (u, v); rw [← map_add]; simp

private lemma finite_linearEquiv {R α β : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    [AddCommMonoid β] [Module R β] [Finite α] [Finite β] : Finite (α ≃ₗ[R] β) :=
  Finite.of_injective (fun e : α ≃ₗ[R] β ↦ (e : α → β)) DFunLike.coe_injective

namespace Submodule

/-- Over a finite field $F$, for any finite-dimensional $F$-vector space $V$ of dimension
$n = \dim_F V$ and any $k \le n$, the number of ordered complementary subspace pairs $(W_1, W_2)$
with $\dim_F W_1 = k$ satisfies
`Nat.card ... * (glOrder q k * glOrder q (n - k)) = glOrder q n`. -/
theorem natCard_isCompl_and_finrank_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk : k ≤ Module.finrank F V) :
    Nat.card {p : Submodule F V × Submodule F V // IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k} *
        (Matrix.glOrder (Fintype.card F) k *
          Matrix.glOrder (Fintype.card F) (Module.finrank F V - k)) =
      Matrix.glOrder (Fintype.card F) (Module.finrank F V) := by
  classical
  have : Finite V := Finite.of_equiv _ (Module.finBasis F V).equivFun.symm.toEquiv
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (Submodule F V)
  let P := {p : Submodule F V × Submodule F V // IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k}
  have hLhs := Nat.card_congr (isComplFinrankEquivLinearEquiv (F := F) (V := V) (k := k))
  have hRhs : Nat.card (((Fin k → F) × (Fin (Module.finrank F V - k) → F)) ≃ₗ[F] V) =
      Matrix.glOrder (Fintype.card F) (Module.finrank F V) := by
    let eSum : ((Fin k → F) × (Fin (Module.finrank F V - k) → F)) ≃ₗ[F]
        (Fin (Module.finrank F V) → F) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin (Module.finrank F V - k)) F F).symm.trans
        (LinearEquiv.funCongrLeft F F
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))).symm)
    let eCongr : (((Fin k → F) × (Fin (Module.finrank F V - k) → F)) ≃ₗ[F] V) ≃
        ((Fin (Module.finrank F V) → F) ≃ₗ[F] V) :=
      { toFun := fun φ ↦ eSum.symm.trans φ, invFun := fun ψ ↦ eSum.trans ψ
        left_inv := fun φ ↦ by ext x; simp, right_inv := fun ψ ↦ by ext x; simp }
    rw [Nat.card_congr eCongr]; exact natCard_linearEquiv_fun_eq_glOrder rfl
  rw [hRhs] at hLhs
  have hconst : ∀ p : P,
      Nat.card (((Fin k → F) ≃ₗ[F] p.1.1) × ((Fin (Module.finrank F V - k) → F) ≃ₗ[F] p.1.2)) =
        Matrix.glOrder (Fintype.card F) k *
          Matrix.glOrder (Fintype.card F) (Module.finrank F V - k) := fun p ↦ by
    have hp2 : Module.finrank F p.1.2 = Module.finrank F V - k := by
      have hsum := Submodule.finrank_add_eq_of_isCompl p.2.1; have hp1 := p.2.2; omega
    rw [Nat.card_prod, natCard_linearEquiv_fun_eq_glOrder p.2.2,
      natCard_linearEquiv_fun_eq_glOrder hp2]
  have : ∀ p : P,
      Finite (((Fin k → F) ≃ₗ[F] p.1.1) × ((Fin (Module.finrank F V - k) → F) ≃ₗ[F] p.1.2)) :=
    fun p ↦ by
      have : Finite p.1.1 := Subtype.finite; have : Finite p.1.2 := Subtype.finite
      have : Finite ((Fin k → F) ≃ₗ[F] p.1.1) := finite_linearEquiv
      have : Finite ((Fin (Module.finrank F V - k) → F) ≃ₗ[F] p.1.2) := finite_linearEquiv
      infer_instance
  rw [← hLhs, Nat.card_sigma, Finset.sum_congr rfl (fun p _ ↦ hconst p), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card (α := P), smul_eq_mul]

end Submodule

private lemma natCard_end_isNilpotent_eq_matrix {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {k : ℕ} (hk : Module.finrank F W = k) :
    Nat.card {f : Module.End F W // IsNilpotent f} =
      Nat.card {A : Matrix (Fin k) (Fin k) F // IsNilpotent A} := by
  let φ := (LinearMap.toMatrixAlgEquiv ((Module.finBasis F W).reindex (finCongr hk))).toRingEquiv
  exact Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨φ f, hf.map φ⟩, invFun := fun ⟨A, hA⟩ ↦ ⟨φ.symm A, hA.map φ.symm⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (φ.symm_apply_apply f)
      right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (φ.apply_symm_apply A) }

private lemma fine_herstein_sum_identity {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.card {A : Matrix (Fin k) (Fin k) F // IsNilpotent A} : ℚ) /
          (Matrix.glOrder (Fintype.card F) k : ℚ) =
      (Fintype.card F : ℚ) ^ (n ^ 2) / (Matrix.glOrder (Fintype.card F) n : ℚ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  let := Fintype.ofFinite (Submodule F (Fin n → F))
  let P := {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) // IsCompl p.1 p.2}
  let idx : P → Fin (n + 1) := fun p ↦
    ⟨Module.finrank F p.1.1, by have := Submodule.finrank_le p.1.1; omega⟩
  have hEndCard : Nat.card (Module.End F (Fin n → F)) = q ^ (n ^ 2) := by
    rw [Nat.card_congr (LinearMap.toMatrixAlgEquiv (Pi.basisFun F (Fin n))).toEquiv,
      Matrix.card_matrix, Nat.card_fin, Nat.card_eq_fintype_card, ← sq]
  have : ∀ p : P,
      Finite ({f₀ : Module.End F p.1.1 // IsNilpotent f₀} × (p.1.2 ≃ₗ[F] p.1.2)) := fun p ↦ by
    have : Finite p.1.1 := Subtype.finite; have : Finite p.1.2 := Subtype.finite
    have : Finite (Module.End F p.1.1) :=
      Finite.of_injective (fun g : Module.End F p.1.1 ↦ (g : p.1.1 → p.1.1)) DFunLike.coe_injective
    have : Finite (p.1.2 ≃ₗ[F] p.1.2) := finite_linearEquiv; infer_instance
  have hSigma : Nat.card (Module.End F (Fin n → F)) =
      ∑ k ∈ Finset.range (n + 1),
        Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k} *
          (Nat.card {A : Matrix (Fin k) (Fin k) F // IsNilpotent A} *
            Matrix.glOrder q (n - k)) := by
    rw [Nat.card_congr (Module.End.fittingEquiv F (Fin n → F)), Nat.card_sigma]
    let eIdx := Equiv.sigmaFiberEquiv idx
    rw [← Fintype.sum_equiv eIdx _ (fun p ↦
      Nat.card ({f₀ : Module.End F p.1.1 // IsNilpotent f₀} × (p.1.2 ≃ₗ[F] p.1.2)))
      (fun _ ↦ rfl), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ x : {p : P // idx p = k},
        Nat.card ({f₀ : Module.End F (eIdx ⟨k, x⟩).1.1 // IsNilpotent f₀} ×
            ((eIdx ⟨k, x⟩).1.2 ≃ₗ[F] (eIdx ⟨k, x⟩).1.2)) =
          Nat.card {A : Matrix (Fin k.1) (Fin k.1) F // IsNilpotent A} *
            Matrix.glOrder q (n - k.1) := fun x ↦ by
      change Nat.card ({f₀ : Module.End F x.1.1.1 // IsNilpotent f₀} × (x.1.1.2 ≃ₗ[F] x.1.1.2)) = _
      have hk1 : Module.finrank F x.1.1.1 = k.1 := congrArg Fin.val x.2
      have hk2 : Module.finrank F x.1.1.2 = n - k.1 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl x.1.2; omega
      rw [Nat.card_prod, natCard_end_isNilpotent_eq_matrix hk1,
        natCard_linearEquiv_self_eq_glOrder, hk2]
    rw [Finset.sum_congr rfl (fun x _ ↦ hconst x), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1; rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨⟨p, hc⟩, hk⟩ ↦ ⟨p, hc, congrArg Fin.val hk⟩
        invFun := fun ⟨p, hc, hk⟩ ↦ ⟨⟨p, hc⟩, Fin.ext hk⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hgln_pos : (0 : ℚ) < (Matrix.glOrder q n : ℚ) := Nat.cast_pos.mpr (Matrix.glOrder_pos hq n)
  rw [eq_div_iff hgln_pos.ne', Finset.sum_mul]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (Nat.card {A : Matrix (Fin k) (Fin k) F // IsNilpotent A} : ℚ) /
          (Matrix.glOrder q k : ℚ) * (Matrix.glOrder q n : ℚ)
      = ∑ k ∈ Finset.range (n + 1),
          ((Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
              IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k} : ℚ) *
            ((Nat.card {A : Matrix (Fin k) (Fin k) F // IsNilpotent A} : ℚ) *
              (Matrix.glOrder q (n - k) : ℚ))) := Finset.sum_congr rfl fun k hk ↦ by
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcompl : (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
              IsCompl p.1 p.2 ∧ Module.finrank F p.1 = k} : ℚ) *
            ((Matrix.glOrder q k : ℚ) * (Matrix.glOrder q (n - k) : ℚ)) =
            (Matrix.glOrder q n : ℚ) := by
          have hc := Submodule.natCard_isCompl_and_finrank_eq (V := Fin n → F) (hdimV.symm ▸ hkle)
          rw [hdimV] at hc; exact_mod_cast hc
        have hglk_ne : (Matrix.glOrder q k : ℚ) ≠ 0 :=
          (Nat.cast_pos.mpr (Matrix.glOrder_pos hq k)).ne'
        rw [← hcompl]; field_simp [hglk_ne]
    _ = (q : ℚ) ^ (n ^ 2) := by exact_mod_cast hSigma.symm.trans hEndCard

/-- **Fine–Herstein Theorem (1958)** for matrices: over a finite field $F$ of cardinality $q$,
there are exactly $q^{n^2 - n}$ nilpotent $n \times n$ matrices over $F$. -/
theorem Matrix.natCard_isNilpotent {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) F // IsNilpotent A} = Fintype.card F ^ (n ^ 2 - n) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  cases n with
  | zero =>
    have h0 := fine_herstein_sum_identity (F := F) 0
    rw [show 0 + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton, Matrix.glOrder_zero,
      Nat.cast_one, div_one, sq, mul_zero, pow_zero] at h0
    exact_mod_cast h0
  | succ m =>
    have hm1 := fine_herstein_sum_identity (F := F) (m + 1)
    have hm0 := fine_herstein_sum_identity (F := F) m
    rw [Finset.sum_range_succ, hm0] at hm1
    have hgl_m_ne : (Matrix.glOrder q m : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Matrix.glOrder_pos hq m)).ne'
    have hgl_m1_ne : (Matrix.glOrder q (m + 1) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (Matrix.glOrder_pos hq (m + 1))).ne'
    have hsucc : (Matrix.glOrder q (m + 1) : ℚ) =
        ((q : ℚ) ^ (m + 1) - 1) * (q : ℚ) ^ m * (Matrix.glOrder q m : ℚ) := by
      have h1 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
      rw [Matrix.glOrder_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow,
        Nat.cast_one, Nat.cast_pow]
    have hcast : (Nat.card {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // IsNilpotent A} : ℚ) =
        (q : ℚ) ^ ((m + 1) ^ 2 - (m + 1)) := by
      have hmul :
          (Nat.card {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // IsNilpotent A} : ℚ) /
              (Matrix.glOrder q (m + 1) : ℚ) * (Matrix.glOrder q (m + 1) : ℚ) =
            ((q : ℚ) ^ ((m + 1) ^ 2) / (Matrix.glOrder q (m + 1) : ℚ) -
                (q : ℚ) ^ (m ^ 2) / (Matrix.glOrder q m : ℚ)) *
              (Matrix.glOrder q (m + 1) : ℚ) :=
        congrArg (· * (Matrix.glOrder q (m + 1) : ℚ)) (eq_sub_of_add_eq' hm1)
      rw [div_mul_cancel₀ _ hgl_m1_ne, sub_mul, div_mul_cancel₀ _ hgl_m1_ne, hsucc,
        show (q : ℚ) ^ (m ^ 2) / (Matrix.glOrder q m : ℚ) *
            (((q : ℚ) ^ (m + 1) - 1) * (q : ℚ) ^ m * (Matrix.glOrder q m : ℚ)) =
          ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ m * (q : ℚ) ^ (m ^ 2)) by
          field_simp [hgl_m_ne]] at hmul
      rw [hmul, ← pow_add, show (m + 1) ^ 2 = (m + 1) + (m + m ^ 2) by ring,
        Nat.add_sub_cancel_left, pow_add]; ring
    exact_mod_cast hcast

/-- **Fine–Herstein Theorem (1958)** for module endomorphisms: over a finite field $F$, there are
exactly $|F|^{(\dim_F V)^2 - \dim_F V}$ nilpotent endomorphisms of $V$. -/
theorem Module.End.natCard_isNilpotent {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Nat.card {f : Module.End F V // IsNilpotent f} =
      Fintype.card F ^ (Module.finrank F V ^ 2 - Module.finrank F V) := by
  rw [natCard_end_isNilpotent_eq_matrix rfl, Matrix.natCard_isNilpotent]

end NilpotentCount

section FixedRankOrbits

namespace Matrix

private lemma stabilizer_inv_mul_eq_iff {K : Type*} [Ring K] {m n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) :
    g.1⁻¹.1 * Matrix.rankNormalForm K m n r * g.2.1 = Matrix.rankNormalForm K m n r ↔
      Matrix.rankNormalForm K m n r * g.2.1 = g.1.1 * Matrix.rankNormalForm K m n r :=
  ⟨fun h ↦ by
    calc
      Matrix.rankNormalForm K m n r * g.2.1
        = (g.1.1 * g.1⁻¹.1) * Matrix.rankNormalForm K m n r * g.2.1 := by simp
      _ = g.1.1 * (g.1⁻¹.1 * Matrix.rankNormalForm K m n r * g.2.1) := by
        simp only [Matrix.mul_assoc]
      _ = g.1.1 * Matrix.rankNormalForm K m n r := by rw [h],
   fun h ↦ by
    calc
      g.1⁻¹.1 * Matrix.rankNormalForm K m n r * g.2.1
        = g.1⁻¹.1 * (Matrix.rankNormalForm K m n r * g.2.1) := by rw [Matrix.mul_assoc]
      _ = g.1⁻¹.1 * (g.1.1 * Matrix.rankNormalForm K m n r) := by rw [h]
      _ = (g.1⁻¹.1 * g.1.1) * Matrix.rankNormalForm K m n r := by rw [← Matrix.mul_assoc]
      _ = Matrix.rankNormalForm K m n r := by simp⟩

/-- Block characterization of the stabilizer equation for `Matrix.rankNormalForm`: writing
$g_1 \in \mathrm{GL}_m(K)$ and $g_2 \in \mathrm{GL}_n(K)$ via `finSumFinEquiv` as block matrices
$\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ and $\begin{pmatrix} E & F \\ G & H \end{pmatrix}$,
we have $g_1^{-1} J_{m,n,r} g_2 = J_{m,n,r}$ if and only if $A = E$, $C = 0$, and $F = 0$. -/
theorem rankNormalForm_stabilizer_iff_blocks {K : Type*} [Ring K] {m n r : ℕ}
    (hm : r ≤ m) (hn : r ≤ n)
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K)
    {A : Matrix (Fin r) (Fin r) K} {B : Matrix (Fin r) (Fin (m - r)) K}
    {C : Matrix (Fin (m - r)) (Fin r) K} {D : Matrix (Fin (m - r)) (Fin (m - r)) K}
    {E : Matrix (Fin r) (Fin r) K} {F : Matrix (Fin r) (Fin (n - r)) K}
    {G : Matrix (Fin (n - r)) (Fin r) K} {H : Matrix (Fin (n - r)) (Fin (n - r)) K}
    (hX : g.1.1.submatrix (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))) = Matrix.fromBlocks A B C D)
    (hY : g.2.1.submatrix (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))) = Matrix.fromBlocks E F G H) :
    g.1⁻¹.1 * Matrix.rankNormalForm K m n r * g.2.1 = Matrix.rankNormalForm K m n r ↔
      A = E ∧ C = 0 ∧ F = 0 := by
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  rw [stabilizer_inv_mul_eq_iff,
    show (Matrix.rankNormalForm K m n r * g.2.1 = g.1.1 * Matrix.rankNormalForm K m n r) ↔
        (Matrix.rankNormalForm K m n r * g.2.1).submatrix em en =
          (g.1.1 * Matrix.rankNormalForm K m n r).submatrix em en from
      ⟨fun h ↦ by rw [h], fun h ↦ by
        ext i j; simpa [em, en] using congrFun (congrFun h (em.symm i)) (en.symm j)⟩,
    ← Matrix.submatrix_mul_equiv (Matrix.rankNormalForm K m n r) g.2.1 em en en,
    ← Matrix.submatrix_mul_equiv g.1.1 (Matrix.rankNormalForm K m n r) em em en,
    show g.1.1.submatrix em em = Matrix.fromBlocks A B C D from hX,
    show g.2.1.submatrix en en = Matrix.fromBlocks E F G H from hY,
    Matrix.rankNormalForm_submatrix_finSumFinEquiv K hm hn,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.fromBlocks_inj]
  tauto

private lemma rankNormalForm_stabilizer_iff_toBlocks {K : Type*} [Ring K] {m n r : ℕ}
    (hr : r ≤ min m n)
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) :
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))
    g.1⁻¹.1 * Matrix.rankNormalForm K m n r * g.2.1 = Matrix.rankNormalForm K m n r ↔
      (g.1.1.submatrix em em).toBlocks₁₁ = (g.2.1.submatrix en en).toBlocks₁₁ ∧
        (g.1.1.submatrix em em).toBlocks₂₁ = 0 ∧ (g.2.1.submatrix en en).toBlocks₁₂ = 0 :=
  rankNormalForm_stabilizer_iff_blocks (le_trans hr (min_le_left m n))
    (le_trans hr (min_le_right m n)) g
    (Matrix.fromBlocks_toBlocks _).symm (Matrix.fromBlocks_toBlocks _).symm

private lemma isUnit_det_blocks_of_stabilizer {F : Type*} [Field F] {m n r : ℕ} (hr : r ≤ min m n)
    {g : Matrix.GeneralLinearGroup (Fin m) F × Matrix.GeneralLinearGroup (Fin n) F}
    (hg : g.1⁻¹.1 * Matrix.rankNormalForm F m n r * g.2.1 = Matrix.rankNormalForm F m n r) :
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))
    IsUnit (g.1.1.submatrix em em).toBlocks₁₁.det ∧
      IsUnit (g.1.1.submatrix em em).toBlocks₂₂.det ∧
      IsUnit (g.2.1.submatrix en en).toBlocks₂₂.det := by
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))
  let X' := g.1.1.submatrix em em; let Y' := g.2.1.submatrix en en
  have hblk := (rankNormalForm_stabilizer_iff_toBlocks hr g).mp hg
  have hXdet : IsUnit X'.det :=
    (Matrix.isUnit_iff_isUnit_det X').mp (g.1.isUnit.map (Matrix.reindexRingEquiv F em).symm)
  have hYdet : IsUnit Y'.det :=
    (Matrix.isUnit_iff_isUnit_det Y').mp (g.2.isUnit.map (Matrix.reindexRingEquiv F en).symm)
  have hXfb : X' = Matrix.fromBlocks X'.toBlocks₁₁ X'.toBlocks₁₂ 0 X'.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X']
    rw [hblk.2.1]
  have hYfb : Y' = Matrix.fromBlocks Y'.toBlocks₁₁ 0 Y'.toBlocks₂₁ Y'.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y']
    rw [hblk.2.2]
  rw [hXfb, Matrix.det_fromBlocks_zero₂₁] at hXdet
  rw [hYfb, Matrix.det_fromBlocks_zero₁₂] at hYdet
  exact ⟨isUnit_of_mul_isUnit_left hXdet, isUnit_of_mul_isUnit_right hXdet,
    isUnit_of_mul_isUnit_right hYdet⟩

private lemma isUnit_det_submatrix_fromBlocks_upper {F : Type*} [Field F] {m r : ℕ} (hm : r ≤ m)
    (uA : Matrix.GeneralLinearGroup (Fin r) F) (B : Matrix (Fin r) (Fin (m - r)) F)
    (uD : Matrix.GeneralLinearGroup (Fin (m - r)) F) :
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
    IsUnit ((Matrix.fromBlocks uA.1 B 0 uD.1).submatrix em.symm em.symm).det := by
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
  rw [← Matrix.isUnit_iff_isUnit_det]
  change IsUnit ((Matrix.reindexRingEquiv F em) (Matrix.fromBlocks uA.1 B 0 uD.1))
  refine IsUnit.map (Matrix.reindexRingEquiv F em) ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det uA.1).mp uA.isUnit).mul
    ((Matrix.isUnit_iff_isUnit_det uD.1).mp uD.isUnit)

private lemma isUnit_det_submatrix_fromBlocks_lower {F : Type*} [Field F] {n r : ℕ} (hn : r ≤ n)
    (uA : Matrix.GeneralLinearGroup (Fin r) F) (G : Matrix (Fin (n - r)) (Fin r) F)
    (uH : Matrix.GeneralLinearGroup (Fin (n - r)) F) :
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    IsUnit ((Matrix.fromBlocks uA.1 0 G uH.1).submatrix en.symm en.symm).det := by
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  rw [← Matrix.isUnit_iff_isUnit_det]
  change IsUnit ((Matrix.reindexRingEquiv F en) (Matrix.fromBlocks uA.1 0 G uH.1))
  refine IsUnit.map (Matrix.reindexRingEquiv F en) ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂]
  exact ((Matrix.isUnit_iff_isUnit_det uA.1).mp uA.isUnit).mul
    ((Matrix.isUnit_iff_isUnit_det uH.1).mp uH.isUnit)

private lemma submatrix_symm_self {α ι₁ ι₂ κ₁ κ₂ : Type*} (M : Matrix ι₁ κ₁ α)
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) :
    (M.submatrix e₁.symm e₂.symm).submatrix e₁ e₂ = M := by
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

private lemma submatrix_self_symm {α ι₁ ι₂ κ₁ κ₂ : Type*} (M : Matrix ι₂ κ₂ α)
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) :
    (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id]

/-- Explicit decomposition of the two-sided stabilizer of `Matrix.rankNormalForm F m n r` in
$\mathrm{GL}_m(F) \times \mathrm{GL}_n(F)$ into
$\mathrm{GL}_r(F) \times \mathrm{GL}_{m - r}(F) \times \mathrm{GL}_{n - r}(F) \times
F^{r \times (m - r)} \times F^{(n - r) \times r}$. -/
noncomputable def rankNormalFormStabilizerEquiv (F : Type*) [Field F] {m n r : ℕ}
    (hr : r ≤ min m n) :
    {g : Matrix.GeneralLinearGroup (Fin m) F × Matrix.GeneralLinearGroup (Fin n) F //
        g.1⁻¹.1 * Matrix.rankNormalForm F m n r * g.2.1 = Matrix.rankNormalForm F m n r} ≃
      Matrix.GeneralLinearGroup (Fin r) F × Matrix.GeneralLinearGroup (Fin (m - r)) F ×
        Matrix.GeneralLinearGroup (Fin (n - r)) F × Matrix (Fin r) (Fin (m - r)) F ×
        Matrix (Fin (n - r)) (Fin r) F where
  toFun s :=
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))
    let hd := isUnit_det_blocks_of_stabilizer hr s.2
    (Matrix.GeneralLinearGroup.mk'' (s.1.1.1.submatrix em em).toBlocks₁₁ hd.1,
      Matrix.GeneralLinearGroup.mk'' (s.1.1.1.submatrix em em).toBlocks₂₂ hd.2.1,
      Matrix.GeneralLinearGroup.mk'' (s.1.2.1.submatrix en en).toBlocks₂₂ hd.2.2,
      (s.1.1.1.submatrix em em).toBlocks₁₂, (s.1.2.1.submatrix en en).toBlocks₂₁)
  invFun d :=
    let hm := le_trans hr (min_le_left m n)
    let hn := le_trans hr (min_le_right m n)
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    let uX := Matrix.GeneralLinearGroup.mk''
      ((Matrix.fromBlocks d.1.1 d.2.2.2.1 0 d.2.1.1).submatrix em.symm em.symm)
      (isUnit_det_submatrix_fromBlocks_upper hm d.1 d.2.2.2.1 d.2.1)
    let uY := Matrix.GeneralLinearGroup.mk''
      ((Matrix.fromBlocks d.1.1 0 d.2.2.2.2 d.2.2.1.1).submatrix en.symm en.symm)
      (isUnit_det_submatrix_fromBlocks_lower hn d.1 d.2.2.2.2 d.2.2.1)
    ⟨(uX, uY), (rankNormalForm_stabilizer_iff_blocks hm hn (uX, uY)
      (by simp only [uX, Matrix.GeneralLinearGroup.val_mk'']; exact submatrix_symm_self _ em em)
      (by
        simp only [uY, Matrix.GeneralLinearGroup.val_mk'']
        exact submatrix_symm_self _ en en)).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv := fun ⟨g, hg⟩ ↦ by
    dsimp only
    have hblk := (rankNormalForm_stabilizer_iff_toBlocks hr g).mp hg
    ext1; ext1
    · apply Units.ext; simp only [Matrix.GeneralLinearGroup.val_mk'']
      rw [← hblk.2.1, Matrix.fromBlocks_toBlocks, submatrix_self_symm]
    · apply Units.ext; simp only [Matrix.GeneralLinearGroup.val_mk'']
      rw [hblk.1, ← hblk.2.2, Matrix.fromBlocks_toBlocks, submatrix_self_symm]
  right_inv := fun ⟨uA, uD, uH, B, G⟩ ↦ by
    dsimp only
    ext1
    · apply Units.ext; simp only [Matrix.GeneralLinearGroup.val_mk'']
      rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₁₁]
    · ext1
      · apply Units.ext; simp only [Matrix.GeneralLinearGroup.val_mk'']
        rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₂₂]
      · ext1
        · apply Units.ext; simp only [Matrix.GeneralLinearGroup.val_mk'']
          rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₂₂]
        · ext1 <;> simp only [Matrix.GeneralLinearGroup.val_mk'']
          · rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₁₂]
          · rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₂₁]

/-- Block-component evaluation of `Matrix.rankNormalFormStabilizerEquiv`. -/
theorem rankNormalFormStabilizerEquiv_apply {F : Type*} [Field F] {m n r : ℕ} (hr : r ≤ min m n)
    (s : {g : Matrix.GeneralLinearGroup (Fin m) F × Matrix.GeneralLinearGroup (Fin n) F //
        g.1⁻¹.1 * Matrix.rankNormalForm F m n r * g.2.1 = Matrix.rankNormalForm F m n r}) :
    let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))
    let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))
    ((rankNormalFormStabilizerEquiv F hr s).1.1, (rankNormalFormStabilizerEquiv F hr s).2.1.1,
      (rankNormalFormStabilizerEquiv F hr s).2.2.1.1,
      (rankNormalFormStabilizerEquiv F hr s).2.2.2.1,
      (rankNormalFormStabilizerEquiv F hr s).2.2.2.2) =
      ((s.1.1.1.submatrix em em).toBlocks₁₁, (s.1.1.1.submatrix em em).toBlocks₂₂,
        (s.1.2.1.submatrix en en).toBlocks₂₂, (s.1.1.1.submatrix em em).toBlocks₁₂,
        (s.1.2.1.submatrix en en).toBlocks₂₁) := by
  simp [rankNormalFormStabilizerEquiv]

@[simp]
theorem coe_fst_rankNormalFormStabilizerEquiv_symm_apply {F : Type*} [Field F] {m n r : ℕ}
    (hr : r ≤ min m n)
    (d : Matrix.GeneralLinearGroup (Fin r) F × Matrix.GeneralLinearGroup (Fin (m - r)) F ×
      Matrix.GeneralLinearGroup (Fin (n - r)) F × Matrix (Fin r) (Fin (m - r)) F ×
      Matrix (Fin (n - r)) (Fin r) F) :
    (((rankNormalFormStabilizerEquiv F hr).symm d).1.1 : Matrix (Fin m) (Fin m) F) =
      (Matrix.fromBlocks d.1.1 d.2.2.2.1 0 d.2.1.1).submatrix
        (finSumFinEquiv.trans
          (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))).symm
        (finSumFinEquiv.trans
          (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_left m n))))).symm := by
  simp [rankNormalFormStabilizerEquiv]

@[simp]
theorem coe_snd_rankNormalFormStabilizerEquiv_symm_apply {F : Type*} [Field F] {m n r : ℕ}
    (hr : r ≤ min m n)
    (d : Matrix.GeneralLinearGroup (Fin r) F × Matrix.GeneralLinearGroup (Fin (m - r)) F ×
      Matrix.GeneralLinearGroup (Fin (n - r)) F × Matrix (Fin r) (Fin (m - r)) F ×
      Matrix (Fin (n - r)) (Fin r) F) :
    (((rankNormalFormStabilizerEquiv F hr).symm d).1.2 : Matrix (Fin n) (Fin n) F) =
      (Matrix.fromBlocks d.1.1 0 d.2.2.2.2 d.2.2.1.1).submatrix
        (finSumFinEquiv.trans
          (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))).symm
        (finSumFinEquiv.trans
          (finCongr (Nat.add_sub_cancel' (le_trans hr (min_le_right m n))))).symm := by
  simp [rankNormalFormStabilizerEquiv]

private lemma stabilizer_pow_exp_eq {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) :
    (m - r) * r + r * (n - r) = r * (m + n) - 2 * r ^ 2 := by
  apply Nat.eq_sub_of_add_eq
  calc
    (m - r) * r + r * (n - r) + 2 * r ^ 2
      = ((m - r) * r + r * r) + (r * (n - r) + r * r) := by ring
    _ = (m - r + r) * r + r * (n - r + r) := by rw [← Nat.add_mul, ← Nat.mul_add]
    _ = m * r + r * n := by rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]
    _ = r * (m + n) := by ring

/-- Exact cardinality of the stabilizer of `Matrix.rankNormalForm F m n r` in
$\mathrm{GL}_m(F) \times \mathrm{GL}_n(F)$ over a finite field $F$ for $r \le \min(m, n)$. -/
theorem natCard_rankNormalFormStabilizer {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    Nat.card {g : Matrix.GeneralLinearGroup (Fin m) F × Matrix.GeneralLinearGroup (Fin n) F //
        g.1⁻¹.1 * Matrix.rankNormalForm F m n r * g.2.1 = Matrix.rankNormalForm F m n r} =
      Matrix.glOrder (Fintype.card F) r * Matrix.glOrder (Fintype.card F) (m - r) *
        Matrix.glOrder (Fintype.card F) (n - r) *
        Fintype.card F ^ (r * (m + n) - 2 * r ^ 2) := by
  rw [Nat.card_congr (rankNormalFormStabilizerEquiv F hr),
    Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    natCard_GL_eq_glOrder, natCard_GL_eq_glOrder, natCard_GL_eq_glOrder,
    Matrix.card_matrix, Matrix.card_matrix]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← pow_add, stabilizer_pow_exp_eq (le_trans hr (min_le_left m n))
    (le_trans hr (min_le_right m n))]
  ring

/-- Strict positivity of the stabilizer cardinality expression for every integer $q \ge 2$. -/
theorem rankNormalFormStabilizer_card_pos {q m n r : ℕ} (hq : 2 ≤ q) :
    0 < Matrix.glOrder q r * Matrix.glOrder q (m - r) * Matrix.glOrder q (n - r) *
      q ^ (r * (m + n) - 2 * r ^ 2) :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (glOrder_pos hq r) (glOrder_pos hq (m - r)))
    (glOrder_pos hq (n - r))) (Nat.pow_pos (by omega))

/-- Orbit-stabilizer product formula for the number of $m \times n$ matrices of rank $r$ over a
finite field $F$ ($r \le \min(m, n)$). -/
theorem natCard_rank_eq_mul_stabilizer {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    Nat.card {A : Matrix (Fin m) (Fin n) F // A.rank = r} *
        (Matrix.glOrder (Fintype.card F) r * Matrix.glOrder (Fintype.card F) (m - r) *
          Matrix.glOrder (Fintype.card F) (n - r) *
          Fintype.card F ^ (r * (m + n) - 2 * r ^ 2)) =
      Matrix.glOrder (Fintype.card F) m * Matrix.glOrder (Fintype.card F) n := by
  classical
  let G := Matrix.GeneralLinearGroup (Fin m) F × Matrix.GeneralLinearGroup (Fin n) F
  have : Finite (Matrix.GeneralLinearGroup (Fin m) F) :=
    Finite.of_injective Units.val Units.val_injective
  have : Finite (Matrix.GeneralLinearGroup (Fin n) F) :=
    Finite.of_injective Units.val Units.val_injective
  have : Finite G := inferInstance
  let R := {A : Matrix (Fin m) (Fin n) F // A.rank = r}
  let J := Matrix.rankNormalForm F m n r
  let Φ : G → R := fun g ↦ ⟨g.1⁻¹.1 * J * g.2.1, by
    rw [Matrix.rank_mul_right_of_isUnit _ g.2.isUnit,
      Matrix.rank_mul_left_of_isUnit g.1⁻¹.isUnit, Matrix.rankNormalForm_rank hr]⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨A, hA⟩
    obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm A
    refine ⟨(uX, uY⁻¹), Subtype.ext ?_⟩
    have hJ : uX.1 * A * uY.1 = J := by simpa only [J, hA] using hXY
    calc
      uX⁻¹.1 * J * uY⁻¹.1 = uX⁻¹.1 * (uX.1 * A * uY.1) * uY⁻¹.1 := by rw [hJ]
      _ = (uX⁻¹.1 * uX.1) * A * (uY.1 * uY⁻¹.1) := by simp only [Matrix.mul_assoc]
      _ = A := by simp
  have hfib : ∀ a : R,
      Nat.card {g : G // Φ g = a} = Nat.card {h : G // h.1⁻¹.1 * J * h.2.1 = J} := fun a ↦ by
    obtain ⟨g₀, rfl⟩ := hsurj a
    exact Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨(g.1 * g₀.1⁻¹, g.2 * g₀.2⁻¹), by
          have hgval : g.1⁻¹.1 * J * g.2.1 = g₀.1⁻¹.1 * J * g₀.2.1 := congrArg Subtype.val hg
          have hinv : ((g.1 * g₀.1⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) = g₀.1 * g.1⁻¹ := by
            rw [_root_.mul_inv_rev, inv_inv]
          change ((g.1 * g₀.1⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin m) F).1 * J *
            (g.2 * g₀.2⁻¹).1 = J
          rw [hinv]
          calc
            (g₀.1 * g.1⁻¹).1 * J * (g.2 * g₀.2⁻¹).1
              = g₀.1.1 * (g.1⁻¹.1 * J * g.2.1) * g₀.2⁻¹.1 := by
                simp only [Units.val_mul, Matrix.mul_assoc]
            _ = (g₀.1.1 * g₀.1⁻¹.1) * J * (g₀.2.1 * g₀.2⁻¹.1) := by
                rw [hgval]; simp only [Matrix.mul_assoc]
            _ = J := by simp⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨(h.1 * g₀.1, h.2 * g₀.2), Subtype.ext <| by
          have hinv : ((h.1 * g₀.1)⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) = g₀.1⁻¹ * h.1⁻¹ :=
            _root_.mul_inv_rev h.1 g₀.1
          change ((h.1 * g₀.1)⁻¹ : Matrix.GeneralLinearGroup (Fin m) F).1 * J *
            (h.2 * g₀.2).1 = g₀.1⁻¹.1 * J * g₀.2.1
          rw [hinv]
          calc
            (g₀.1⁻¹ * h.1⁻¹).1 * J * (h.2 * g₀.2).1
              = g₀.1⁻¹.1 * (h.1⁻¹.1 * J * h.2.1) * g₀.2.1 := by
                simp only [Units.val_mul, Matrix.mul_assoc]
            _ = g₀.1⁻¹.1 * J * g₀.2.1 := by rw [hh]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp))
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
  have hGcard : Nat.card G =
      Matrix.glOrder (Fintype.card F) m * Matrix.glOrder (Fintype.card F) n := by
    rw [Nat.card_prod, natCard_GL_eq_glOrder, natCard_GL_eq_glOrder]
  rw [← natCard_rankNormalFormStabilizer hr, ← hGcard,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv Φ), Nat.card_sigma,
    Finset.sum_congr rfl (fun a _ ↦ hfib a), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card (α := R), smul_eq_mul]

/-- Rational division formula for the number of $m \times n$ matrices of rank $r$ over a finite
field $F$ ($r \le \min(m, n)$). -/
theorem cast_natCard_rank_eq_div {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    (Nat.card {A : Matrix (Fin m) (Fin n) F // A.rank = r} : ℚ) =
      ((Matrix.glOrder (Fintype.card F) m : ℚ) * (Matrix.glOrder (Fintype.card F) n : ℚ)) /
        ((Matrix.glOrder (Fintype.card F) r : ℚ) *
          (Matrix.glOrder (Fintype.card F) (m - r) : ℚ) *
          (Matrix.glOrder (Fintype.card F) (n - r) : ℚ) *
          (Fintype.card F : ℚ) ^ (r * (m + n) - 2 * r ^ 2)) := by
  have hpos : (0 : ℚ) <
      (Matrix.glOrder (Fintype.card F) r : ℚ) *
        (Matrix.glOrder (Fintype.card F) (m - r) : ℚ) *
        (Matrix.glOrder (Fintype.card F) (n - r) : ℚ) *
        (Fintype.card F : ℚ) ^ (r * (m + n) - 2 * r ^ 2) := by
    exact_mod_cast rankNormalFormStabilizer_card_pos (m := m) (n := n) (r := r) Fintype.one_lt_card
  rw [eq_div_iff hpos.ne']
  exact_mod_cast natCard_rank_eq_mul_stabilizer (F := F) hr

private lemma fromBlocks_zero₂₁_zero₂₂_pow_succ {R : Type*} [Semiring R] {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin s) R) (k : ℕ) :
    (Matrix.fromBlocks A B (0 : Matrix (Fin s) (Fin r) R) (0 : Matrix (Fin s) (Fin s) R)) ^
        (k + 1) = Matrix.fromBlocks (A ^ (k + 1)) (A ^ k * B) 0 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k + 1), ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← pow_succ]

private lemma isNilpotent_fromBlocks_zero₂₁_zero₂₂_iff {R : Type*} [Semiring R] {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin s) R) :
    IsNilpotent
        (Matrix.fromBlocks A B (0 : Matrix (Fin s) (Fin r) R) (0 : Matrix (Fin s) (Fin s) R)) ↔
      IsNilpotent A := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩⟩
  · have hk1 : (Matrix.fromBlocks A B (0 : Matrix (Fin s) (Fin r) R)
        (0 : Matrix (Fin s) (Fin s) R)) ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
    rw [fromBlocks_zero₂₁_zero₂₂_pow_succ, ← Matrix.fromBlocks_zero] at hk1
    exact (Matrix.fromBlocks_inj.mp hk1).1
  · rw [fromBlocks_zero₂₁_zero₂₂_pow_succ, pow_succ, hk, zero_mul, Matrix.zero_mul,
      Matrix.fromBlocks_zero]

/-- Over a finite field $F$, for $r \le \min(m, n)$, the number of rectangular $n \times m$
matrices $N$ whose product `Matrix.rankNormalForm F m n r * N` is nilpotent equals
$|F|^{m n - r}$. -/
theorem natCard_isNilpotent_rankNormalForm_mul {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    Nat.card {N : Matrix (Fin n) (Fin m) F //
        IsNilpotent (Matrix.rankNormalForm F m n r * N)} =
      Fintype.card F ^ (m * n - r) := by
  have hm : r ≤ m := le_trans hr (min_le_left m n)
  have hn : r ≤ n := le_trans hr (min_le_right m n)
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  let φm := Matrix.reindexRingEquiv F em
  have hiff : ∀ N : Matrix (Fin n) (Fin m) F,
      IsNilpotent (Matrix.rankNormalForm F m n r * N) ↔
        IsNilpotent (N.submatrix en em).toBlocks₁₁ := fun N ↦ by
    have hring : IsNilpotent (Matrix.rankNormalForm F m n r * N) ↔
        IsNilpotent (φm.symm (Matrix.rankNormalForm F m n r * N)) :=
      ⟨fun h ↦ h.map φm.symm.toRingHom, fun h ↦ by simpa using h.map φm.toRingHom⟩
    rw [hring]
    change IsNilpotent ((Matrix.rankNormalForm F m n r * N).submatrix em em) ↔ _
    rw [← Matrix.submatrix_mul_equiv (Matrix.rankNormalForm F m n r) N em en em,
      Matrix.rankNormalForm_submatrix_finSumFinEquiv F hm hn]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (N.submatrix en em)]
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    exact isNilpotent_fromBlocks_zero₂₁_zero₂₂_iff _ _
  let eBlock :
      {N : Matrix (Fin n) (Fin m) F // IsNilpotent (Matrix.rankNormalForm F m n r * N)} ≃
        {A : Matrix (Fin r) (Fin r) F // IsNilpotent A} × Matrix (Fin r) (Fin (m - r)) F ×
          Matrix (Fin (n - r)) (Fin r) F × Matrix (Fin (n - r)) (Fin (m - r)) F :=
    { toFun := fun ⟨N, hN⟩ ↦ (⟨(N.submatrix en em).toBlocks₁₁, (hiff N).mp hN⟩,
        (N.submatrix en em).toBlocks₁₂, (N.submatrix en em).toBlocks₂₁,
        (N.submatrix en em).toBlocks₂₂)
      invFun := fun ⟨⟨A, hA⟩, B, C, D⟩ ↦ ⟨(Matrix.fromBlocks A B C D).submatrix en.symm em.symm, by
        rw [hiff, submatrix_symm_self, Matrix.toBlocks_fromBlocks₁₁]; exact hA⟩
      left_inv := fun ⟨N, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [Matrix.fromBlocks_toBlocks, submatrix_self_symm]
      right_inv := fun ⟨⟨A, _⟩, B, C, D⟩ ↦ by
        dsimp only
        have hsub := submatrix_symm_self (Matrix.fromBlocks A B C D) en em
        ext1
        · exact Subtype.ext (by dsimp only; rw [hsub, Matrix.toBlocks_fromBlocks₁₁])
        · ext1
          · dsimp only; rw [hsub, Matrix.toBlocks_fromBlocks₁₂]
          · ext1 <;> dsimp only
            · rw [hsub, Matrix.toBlocks_fromBlocks₂₁]
            · rw [hsub, Matrix.toBlocks_fromBlocks₂₂] }
  rw [Nat.card_congr eBlock, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Matrix.natCard_isNilpotent, Matrix.card_matrix, Matrix.card_matrix, Matrix.card_matrix]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
  congr 1
  have hr2 : r ≤ r ^ 2 := by
    rw [sq]
    cases r with | zero => omega | succ k => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  apply Nat.eq_sub_of_add_eq
  calc
    r ^ 2 - r + ((m - r) * r + (r * (n - r) + (m - r) * (n - r))) + r
      = (r ^ 2 - r + r) + (m - r) * r + r * (n - r) + (m - r) * (n - r) := by ring
    _ = (r + (m - r)) * r + (r + (m - r)) * (n - r) := by rw [Nat.sub_add_cancel hr2]; ring
    _ = m * n := by rw [Nat.add_sub_of_le hm, ← Nat.mul_add, Nat.add_sub_of_le hn]

/-- The universal integer polynomial
$X^{\binom{r}{2}} \binom{m}{r}_X \binom{n}{r}_X \prod_{j=1}^{r} (X^j - 1) \in \mathbb{Z}[X]$
whose value at $q = |F|$ equals the number of $m \times n$ matrices of rank $r$ over $F$. -/
noncomputable def rankOrbitPoly (m n r : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ r.choose 2 * QAnalogue.polyQBinom ℤ m r * QAnalogue.polyQBinom ℤ n r *
    ∏ j ∈ Finset.Icc 1 r, (Polynomial.X ^ j - 1)

/-- Definitional unfolding of `Matrix.rankOrbitPoly`. -/
theorem rankOrbitPoly_def (m n r : ℕ) :
    rankOrbitPoly m n r =
      Polynomial.X ^ r.choose 2 * QAnalogue.polyQBinom ℤ m r * QAnalogue.polyQBinom ℤ n r *
        ∏ j ∈ Finset.Icc 1 r, (Polynomial.X ^ j - 1) := by rfl

private lemma cast_glOrder_eq_qFactorial {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    (glOrder q d : ℚ) =
      (q : ℚ) ^ d.choose 2 * ((q : ℚ) - 1) ^ d * QAnalogue.qFactorial (q : ℚ) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ q ^ (d + 1) := Nat.one_le_pow (d + 1) q hq
    have hch : (d + 1).choose 2 = d.choose 2 + d := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [glOrder_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
      Nat.cast_pow, ih, ← QAnalogue.qInt_mul_sub_one (q : ℚ) (d + 1), hch, pow_add,
      pow_succ ((q : ℚ) - 1) d, QAnalogue.qFactorial_succ]
    ring

private lemma prod_Icc_pow_sub_one_eq_qFactorial (Q : ℚ) (r : ℕ) :
    ∏ j ∈ Finset.Icc 1 r, (Q ^ j - 1) = (Q - 1) ^ r * QAnalogue.qFactorial Q r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos r), ih,
      ← QAnalogue.qInt_mul_sub_one Q (r + 1), pow_succ (Q - 1) r, QAnalogue.qFactorial_succ]
    ring

private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_assoc, ← Nat.add_assoc a b 1, Nat.choose_succ_succ (a + b) 1,
      Nat.choose_succ_succ b 1, ih]
    simp only [Nat.choose_one_right]; ring

/-- Over any finite field $F$ of cardinality $q$ and any $r \le \min(m, n)$, evaluating
`Matrix.rankOrbitPoly m n r` at $q$ gives (in $\mathbb{Q}$) the exact number of $m \times n$
matrices over $F$ of rank $r$. -/
theorem cast_eval_rankOrbitPoly_eq_natCard_rank {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    ((Polynomial.eval (Fintype.card F : ℤ) (Matrix.rankOrbitPoly m n r) : ℤ) : ℚ) =
      (Nat.card {A : Matrix (Fin m) (Fin n) F // A.rank = r} : ℚ) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hm : r ≤ m := le_trans hr (min_le_left m n)
  have hn : r ≤ n := le_trans hr (min_le_right m n)
  set Q : ℚ := (q : ℚ)
  have heval : ((Polynomial.eval (q : ℤ) (rankOrbitPoly m n r) : ℤ) : ℚ) =
      Q ^ r.choose 2 * QAnalogue.qBinom Q m r * QAnalogue.qBinom Q n r *
        ((Q - 1) ^ r * QAnalogue.qFactorial Q r) := by
    rw [rankOrbitPoly_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      QAnalogue.eval_polyQBinom, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_prod, Int.cast_sub, Int.cast_one]
    have hbm : ((QAnalogue.qBinom (q : ℤ) m r : ℤ) : ℚ) = QAnalogue.qBinom Q m r := by
      have h := QAnalogue.map_qBinom (Int.castRingHom ℚ) (q : ℤ) m r
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
    have hbn : ((QAnalogue.qBinom (q : ℤ) n r : ℤ) : ℚ) = QAnalogue.qBinom Q n r := by
      have h := QAnalogue.map_qBinom (Int.castRingHom ℚ) (q : ℤ) n r
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
    rw [hbm, hbn, prod_Icc_pow_sub_one_eq_qFactorial]
  rw [cast_natCard_rank_eq_div hr, eq_div_iff (by
    exact_mod_cast (rankNormalFormStabilizer_card_pos (m := m) (n := n) (r := r) hq2).ne'),
    heval, cast_glOrder_eq_qFactorial hq1 r, cast_glOrder_eq_qFactorial hq1 (m - r),
    cast_glOrder_eq_qFactorial hq1 (n - r), cast_glOrder_eq_qFactorial hq1 m,
    cast_glOrder_eq_qFactorial hq1 n]
  have hexpQ : r.choose 2 + r.choose 2 + (m - r).choose 2 + (n - r).choose 2 +
      (r * (m + n) - 2 * r ^ 2) = m.choose 2 + n.choose 2 := by
    have hm_ch : m.choose 2 = r.choose 2 + (m - r).choose 2 + r * (m - r) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hm]
      exact choose_two_add r (m - r)
    have hn_ch : n.choose 2 = r.choose 2 + (n - r).choose 2 + r * (n - r) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hn]
      exact choose_two_add r (n - r)
    rw [← stabilizer_pow_exp_eq hm hn, hm_ch, hn_ch]; ring
  have hpowQ : Q ^ r.choose 2 * Q ^ r.choose 2 * Q ^ (m - r).choose 2 * Q ^ (n - r).choose 2 *
      Q ^ (r * (m + n) - 2 * r ^ 2) = Q ^ m.choose 2 * Q ^ n.choose 2 := by
    simp only [← pow_add, hexpQ]
  have hpowQ1 : (Q - 1) ^ r * (Q - 1) ^ r * (Q - 1) ^ (m - r) * (Q - 1) ^ (n - r) =
      (Q - 1) ^ m * (Q - 1) ^ n := by
    calc
      (Q - 1) ^ r * (Q - 1) ^ r * (Q - 1) ^ (m - r) * (Q - 1) ^ (n - r)
        = ((Q - 1) ^ r * (Q - 1) ^ (m - r)) * ((Q - 1) ^ r * (Q - 1) ^ (n - r)) := by ring
      _ = (Q - 1) ^ m * (Q - 1) ^ n := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hm, Nat.add_sub_cancel' hn]
  calc
    Q ^ r.choose 2 * QAnalogue.qBinom Q m r * QAnalogue.qBinom Q n r *
        ((Q - 1) ^ r * QAnalogue.qFactorial Q r) *
        (Q ^ r.choose 2 * (Q - 1) ^ r * QAnalogue.qFactorial Q r *
          (Q ^ (m - r).choose 2 * (Q - 1) ^ (m - r) * QAnalogue.qFactorial Q (m - r)) *
          (Q ^ (n - r).choose 2 * (Q - 1) ^ (n - r) * QAnalogue.qFactorial Q (n - r)) *
          Q ^ (r * (m + n) - 2 * r ^ 2))
      = (Q ^ r.choose 2 * Q ^ r.choose 2 * Q ^ (m - r).choose 2 * Q ^ (n - r).choose 2 *
          Q ^ (r * (m + n) - 2 * r ^ 2)) *
        ((Q - 1) ^ r * (Q - 1) ^ r * (Q - 1) ^ (m - r) * (Q - 1) ^ (n - r)) *
        (QAnalogue.qBinom Q m r * (QAnalogue.qFactorial Q r * QAnalogue.qFactorial Q (m - r))) *
        (QAnalogue.qBinom Q n r * (QAnalogue.qFactorial Q r * QAnalogue.qFactorial Q (n - r))) := by
          ring
    _ = Q ^ m.choose 2 * (Q - 1) ^ m * QAnalogue.qFactorial Q m *
          (Q ^ n.choose 2 * (Q - 1) ^ n * QAnalogue.qFactorial Q n) := by
          rw [hpowQ, hpowQ1, QAnalogue.qBinom_mul_qFactorial Q hm,
            QAnalogue.qBinom_mul_qFactorial Q hn]; ring

/-- Integer specialization of `Matrix.cast_eval_rankOrbitPoly_eq_natCard_rank`: evaluating
`Matrix.rankOrbitPoly m n r` in $\mathbb{Z}$ at $|F|$ yields the exact rank-$r$ matrix count. -/
theorem eval_rankOrbitPoly_eq_natCard_rank {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (hr : r ≤ min m n) :
    Polynomial.eval (Fintype.card F : ℤ) (Matrix.rankOrbitPoly m n r) =
      (Nat.card {A : Matrix (Fin m) (Fin n) F // A.rank = r} : ℤ) := by
  exact_mod_cast cast_eval_rankOrbitPoly_eq_natCard_rank (F := F) hr

end Matrix

end FixedRankOrbits

section Benchmarks

namespace Matrix

/-- Concrete benchmark: there are $4$ nilpotent $2 \times 2$ matrices over $\mathbb{F}_2$. -/
theorem natCard_isNilpotent_fin_two_zmod_two :
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // IsNilpotent A} = 4 := by
  rw [Matrix.natCard_isNilpotent, ZMod.card]; norm_num

/-- Concrete benchmark: there are $64$ nilpotent $3 \times 3$ matrices over $\mathbb{F}_2$. -/
theorem natCard_isNilpotent_fin_three_zmod_two :
    Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // IsNilpotent A} = 64 := by
  rw [Matrix.natCard_isNilpotent, ZMod.card]; norm_num

/-- Evaluating `Matrix.rankOrbitPoly 2 2 1` at $q = 2$ yields $9$. -/
theorem eval_rankOrbitPoly_two_two_one :
    Polynomial.eval (2 : ℤ) (Matrix.rankOrbitPoly 2 2 1) = 9 := by
  rw [rankOrbitPoly_def]; simp [QAnalogue.qInt_succ]

/-- Concrete benchmark: there are $9$ rank-$1$ matrices of size $2 \times 2$ over
$\mathbb{F}_2$. -/
theorem natCard_rank_eq_one_fin_two_zmod_two :
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A.rank = 1} = 9 := by
  have h := eval_rankOrbitPoly_eq_natCard_rank (F := ZMod 2) (m := 2) (n := 2) (r := 1) (by omega)
  rw [ZMod.card, show ((2 : ℕ) : ℤ) = 2 from rfl, eval_rankOrbitPoly_two_two_one] at h
  exact Int.ofNat.inj h.symm

/-- Concrete benchmark: there are $32$ rectangular $3 \times 2$ matrices $N$ over $\mathbb{F}_2$
such that `Matrix.rankNormalForm (ZMod 2) 2 3 1 * N` is nilpotent. -/
theorem natCard_isNilpotent_rankNormalForm_mul_two_three_one_zmod_two :
    Nat.card {N : Matrix (Fin 3) (Fin 2) (ZMod 2) //
        IsNilpotent (Matrix.rankNormalForm (ZMod 2) 2 3 1 * N)} = 32 := by
  rw [natCard_isNilpotent_rankNormalForm_mul (by omega), ZMod.card]; norm_num

end Matrix

end Benchmarks
