module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalDuality

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Local, $S$-Local, and Global Pontryagin Self-Duality on a Number Field

Establishes the full topological group isomorphisms identifying each local completion $F_w$
($w \mid \infty$) and $F_v$ ($v < \infty$), each $S$-local adele ring $\mathbb{A}_{F,S}$, and the
global adele ring $\mathbb{A}_F$ of a number field $F$ with its Pontryagin dual via the standard
additive characters constructed in `LocalCharacters` and `GlobalDuality`.

## Main declarations

* Real and complex self-duality: `realDualityCharacter`, `realPontryaginEquiv`,
  `complexDualityCharacter`, `complexPontryaginEquiv`.
* Archimedean local self-duality: `localInfiniteDualityCharacter`,
  `coe_localInfiniteDualityCharacter_apply`, `localInfinitePontryaginEquiv`,
  `localInfinitePontryaginEquiv_toFun`, `coe_localInfinitePontryaginEquiv_apply`.
* Non-Archimedean local self-duality: `localFiniteDualityCharacter`,
  `coe_localFiniteDualityCharacter_apply`, `localFinitePontryaginEquiv`,
  `localFinitePontryaginEquiv_toFun`, `coe_localFinitePontryaginEquiv_apply`.
* $S$-local and global adelic self-duality: `sDualityCharacter_bijective`,
  `sAdelePontryaginEquiv`, `sAdelePontryaginEquiv_toFun`, `coe_sAdelePontryaginEquiv_apply`,
  `globalDualityCharacter_bijective`, `adelePontryaginEquiv`, `adelePontryaginEquiv_toFun`,
  `coe_adelePontryaginEquiv_apply`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV, §2.2.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapter 5.
-/

open Filter IsDedekindDomain NumberField Set TauCeti TauCeti.GlobalNumberFields Topology
  ValuativeRel
open scoped AdicCompletionExtension BigOperators ENNReal NNReal NumberField
  NumberField.AdeleRing NumberField.AdelicTamagawa Pointwise Real WithZero

namespace NumberField.AdelicTamagawa

section CommonHelpers

private lemma mem_centeredArc_pi_div_two_one : (1 : Circle) ∈ Circle.centeredArc (π / 2) :=
  (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mpr (by simp [Real.pi_pos])

private lemma centeredArc_pi_div_two_mem_nhds_one : Circle.centeredArc (π / 2) ∈ 𝓝 (1 : Circle) :=
  (Circle.isOpen_centeredArc (π / 2)).mem_nhds mem_centeredArc_pi_div_two_one

private lemma eq_one_of_mapsTo_centeredArc_pi_div_two {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] (K : AddSubgroup G) (χ : PontryaginDual (Multiplicative G))
    (hK : ∀ x ∈ K, χ (Multiplicative.ofAdd x) ∈ Circle.centeredArc (π / 2))
    {x : G} (hx : x ∈ K) : χ (Multiplicative.ofAdd x) = 1 :=
  Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ by
    rw [← map_pow, ← ofAdd_nsmul]
    exact hK (n • x) (K.nsmul_mem hx n)

private lemma isOpen_mapsTo_centeredArc {A : Type*} [Monoid A] [TopologicalSpace A]
    {K : Set A} (hK : IsCompact K) :
    IsOpen {χ : PontryaginDual A | Set.MapsTo χ K (Circle.centeredArc (π / 2))} :=
  isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK (Circle.isOpen_centeredArc (π / 2)))

private lemma continuous_mulEquiv_symm_of_continuousAt_one {A B : Type*}
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    (e : A ≃* B) (h1 : ContinuousAt e.symm 1) : Continuous e.symm :=
  continuous_of_continuousAt_one e.symm.toMonoidHom h1

private noncomputable def mulOfAddHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A →+ B) (hf : Continuous f) :
    Multiplicative A →ₜ* Multiplicative B where
  toFun a := Multiplicative.ofAdd (f a.toAdd)
  map_one' := by change Multiplicative.ofAdd (f 0) = Multiplicative.ofAdd 0; rw [map_zero]
  map_mul' a b := by
    change Multiplicative.ofAdd (f (a.toAdd + b.toAdd)) =
      Multiplicative.ofAdd (f a.toAdd + f b.toAdd)
    rw [map_add]
  continuous_toFun := continuous_ofAdd.comp (hf.comp continuous_toAdd)

private lemma coe_finset_prod_circle {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) f s

end CommonHelpers

/-! ### Real and Complex Pontryagin Self-Duality -/

public section

section RealComplexDuality

/-- The canonical Pontryagin duality character homomorphism
$\mathbb{R} \to \widehat{\mathbb{R}}$, sending $a$ to $x \mapsto e^{-2\pi i a x}$. -/
noncomputable def realDualityCharacter :
    Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ) where
  toFun a :=
    { toFun := fun x ↦ Real.fourierChar (-(a.toAdd * x.toAdd))
      map_one' := by change Real.fourierChar (-(a.toAdd * 0)) = 1; simp
      map_mul' := fun x y ↦ by
        change Real.fourierChar (-(a.toAdd * (x.toAdd + y.toAdd))) =
          Real.fourierChar (-(a.toAdd * x.toAdd)) * Real.fourierChar (-(a.toAdd * y.toAdd))
        rw [mul_add, neg_add, Real.fourierChar.map_add_eq_mul]
      continuous_toFun := Real.continuous_fourierChar.comp
        ((continuous_const.mul continuous_toAdd).neg) }
  map_one' := PontryaginDual.ext fun x ↦ by
    change Real.fourierChar (-(0 * x.toAdd)) = 1; simp
  map_mul' a b := PontryaginDual.ext fun x ↦ by
    change Real.fourierChar (-((a.toAdd + b.toAdd) * x.toAdd)) =
      Real.fourierChar (-(a.toAdd * x.toAdd)) * Real.fourierChar (-(b.toAdd * x.toAdd))
    rw [add_mul, neg_add, Real.fourierChar.map_add_eq_mul]
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    Real.continuous_fourierChar.comp
      (((continuous_toAdd.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd)).neg)

@[simp] theorem realDualityCharacter_apply (a x : Multiplicative ℝ) :
    realDualityCharacter a x = Real.fourierChar (-(a.toAdd * x.toAdd)) := by
  rfl

private lemma realDualityCharacter_injective : Function.Injective realDualityCharacter := by
  rw [injective_iff_map_eq_one]
  intro a ha
  refine Multiplicative.toAdd.injective ?_
  change a.toAdd = 0
  by_contra hne
  have h := DFunLike.congr_fun ha (Multiplicative.ofAdd (-(2 * a.toAdd)⁻¹))
  change Real.fourierChar (-(a.toAdd * -(2 * a.toAdd)⁻¹)) = 1 at h
  have hval : -(a.toAdd * -(2 * a.toAdd)⁻¹) = (2⁻¹ : ℝ) := by field_simp [hne]
  rw [hval, Real.fourierChar_apply', show 2 * π * (2⁻¹ : ℝ) = π by ring] at h
  exact Circle.exp_pi_ne_one h

private lemma realDualityCharacter_surjective : Function.Surjective realDualityCharacter := by
  intro χ
  have hcont0 : ContinuousAt (fun t : ℝ ↦ χ (Multiplicative.ofAdd t)) 0 :=
    (χ.continuous.comp continuous_ofAdd).continuousAt
  have hmem : (fun t : ℝ ↦ χ (Multiplicative.ofAdd t)) ⁻¹' Circle.centeredArc (π / 2) ∈
      𝓝 (0 : ℝ) := by
    refine hcont0.preimage_mem_nhds ?_
    change Circle.centeredArc (π / 2) ∈ 𝓝 (χ 1)
    rw [map_one]
    exact centeredArc_pi_div_two_mem_nhds_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hball (t : ℝ) (ht : |t| ≤ δ') : χ (Multiplicative.ofAdd t) ∈ Circle.centeredArc (π / 2) :=
    hδ (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp only [δ'] at ht; linarith)
  set θ : ℝ := Complex.arg (χ (Multiplicative.ofAdd δ') : ℂ)
  set a : ℝ := -θ / (2 * π * δ')
  have hdyadic (k : ℕ) :
      Complex.arg (χ (Multiplicative.ofAdd (δ' / 2 ^ k)) : ℂ) = θ / 2 ^ k := by
    induction k with
    | zero => simp [θ]
    | succ k ih =>
      set z : Circle := χ (Multiplicative.ofAdd (δ' / 2 ^ (k + 1)))
      have hzk_abs : |δ' / 2 ^ (k + 1)| ≤ δ' := by
        rw [abs_of_pos (div_pos hδ'_pos (by positivity))]
        exact div_le_self hδ'_pos.le (one_le_pow₀ one_le_two)
      have hz_arc : |Complex.arg (z : ℂ)| < π / 2 :=
        (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp (hball _ hzk_abs)
      have hz2 : z ^ 2 = χ (Multiplicative.ofAdd (δ' / 2 ^ k)) := by
        rw [sq, ← map_mul, ← ofAdd_add]
        congr 2; ring
      have harg2 : Complex.arg ((z ^ 2 : Circle) : ℂ) = 2 * Complex.arg (z : ℂ) := by
        have hexp : z ^ 2 = Circle.exp (2 * Complex.arg (z : ℂ)) := by
          calc
            z ^ 2 = Circle.exp (Complex.arg (z : ℂ)) * Circle.exp (Complex.arg (z : ℂ)) := by
              rw [sq, Circle.exp_arg]
            _ = Circle.exp (2 * Complex.arg (z : ℂ)) := by rw [← Circle.exp_add, two_mul]
        rw [hexp]
        exact Circle.arg_exp (by linarith [neg_lt_of_abs_lt hz_arc])
          (by linarith [lt_of_abs_lt hz_arc])
      have h2eq : 2 * Complex.arg (z : ℂ) = θ / 2 ^ k := by rw [← harg2, hz2, ih]
      change Complex.arg (z : ℂ) = θ / 2 ^ (k + 1)
      rw [pow_succ, ← div_div, ← h2eq]; ring
  have hdyadic_val (k : ℕ) (m : ℤ) :
      χ (Multiplicative.ofAdd ((m : ℝ) * (δ' / 2 ^ k))) =
        Real.fourierChar (-(a * ((m : ℝ) * (δ' / 2 ^ k)))) := by
    have hbase : χ (Multiplicative.ofAdd (δ' / 2 ^ k)) =
        Real.fourierChar (-(a * (δ' / 2 ^ k))) := by
      rw [← Circle.exp_arg (χ (Multiplicative.ofAdd (δ' / 2 ^ k))), hdyadic k,
        Real.fourierChar_apply']
      congr 1; dsimp only [a]; field_simp [Real.pi_ne_zero, hδ'_pos.ne']
    have hpow : Multiplicative.ofAdd ((m : ℝ) * (δ' / 2 ^ k)) =
        (Multiplicative.ofAdd (δ' / 2 ^ k)) ^ m := by
      rw [← ofAdd_zsmul, zsmul_eq_mul]
    rw [hpow, map_zpow, hbase, Real.fourierChar_apply', Real.fourierChar_apply',
      ← Circle.exp_intCast_mul]
    congr 1; ring
  have hdense : Dense {x : ℝ | ∃ (k : ℕ) (m : ℤ), x = (m : ℝ) * (δ' / 2 ^ k)} := by
    rw [Metric.dense_iff]
    intro x r hr
    have htend : Tendsto (fun k : ℕ ↦ δ' * (2⁻¹ : ℝ) ^ k) atTop (𝓝 (δ' * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at htend
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr)).exists
    have hstep_pos : 0 < δ' / 2 ^ k := div_pos hδ'_pos (by positivity)
    have hstep_lt : δ' / 2 ^ k < r := by simpa [div_eq_mul_inv, inv_pow] using hk
    let m : ℤ := ⌊x / (δ' / 2 ^ k)⌋
    refine ⟨(m : ℝ) * (δ' / 2 ^ k), ?_, k, m, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1' : (m : ℝ) * (δ' / 2 ^ k) ≤ x := (le_div_iff₀ hstep_pos).mp (Int.floor_le _)
    have h2' : x < ((m : ℝ) + 1) * (δ' / 2 ^ k) :=
      (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one _)
    constructor <;> linarith
  refine ⟨Multiplicative.ofAdd a, PontryaginDual.ext fun x ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ realDualityCharacter (Multiplicative.ofAdd a) (Multiplicative.ofAdd t)) =
      (fun t : ℝ ↦ χ (Multiplicative.ofAdd t)) :=
    Continuous.ext_on hdense
      ((realDualityCharacter (Multiplicative.ofAdd a)).continuous.comp continuous_ofAdd)
      (χ.continuous.comp continuous_ofAdd)
      (fun _ ⟨k, m, ht⟩ ↦ ht ▸ (hdyadic_val k m).symm)
  exact congrFun hfun x.toAdd

/-- **Real Pontryagin self-duality:** topological group isomorphism
$\mathbb{R} \simeq \widehat{\mathbb{R}}$ induced by $a \mapsto (x \mapsto e^{-2\pi i a x})$. -/
noncomputable def realPontryaginEquiv :
    Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
  let e : Multiplicative ℝ ≃* PontryaginDual (Multiplicative ℝ) :=
    MulEquiv.ofBijective realDualityCharacter.toMonoidHom
      ⟨realDualityCharacter_injective, realDualityCharacter_surjective⟩
  { toMulEquiv := e
    continuous_toFun := realDualityCharacter.continuous
    continuous_invFun := continuous_mulEquiv_symm_of_continuousAt_one e <| by
      rw [ContinuousAt, map_one, Metric.tendsto_nhds]
      intro ε hε
      set M : ℝ := (4 * ε)⁻¹
      have hM_pos : 0 < M := inv_pos.mpr (by positivity)
      let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) M
      have hK_comp : IsCompact K := isCompact_Icc.image continuous_ofAdd
      let W : Set (PontryaginDual (Multiplicative ℝ)) :=
        {χ | Set.MapsTo χ K (Circle.centeredArc (π / 2))}
      have hW_open : IsOpen W := isOpen_mapsTo_centeredArc hK_comp
      have h1W : (1 : PontryaginDual (Multiplicative ℝ)) ∈ W :=
        fun _ _ ↦ mem_centeredArc_pi_div_two_one
      refine Filter.mem_of_superset (hW_open.mem_nhds h1W) fun χ hχ ↦ ?_
      change dist (e.symm χ).toAdd (0 : ℝ) < ε
      rw [Real.dist_eq, sub_zero]
      set a : ℝ := (e.symm χ).toAdd
      by_contra hge
      have hle : ε ≤ |a| := not_lt.mp hge
      have ha_pos : 0 < |a| := hε.trans_le hle
      set t₀ : ℝ := (4 * |a|)⁻¹
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) M :=
        ⟨by positivity, inv_anti₀ (by positivity) (by linarith)⟩
      have harc : χ (Multiplicative.ofAdd t₀) ∈ Circle.centeredArc (π / 2) :=
        hχ ⟨t₀, ht₀_mem, rfl⟩
      have hχ_eq : χ (Multiplicative.ofAdd t₀) = Real.fourierChar (-(a * t₀)) := by
        have h := DFunLike.congr_fun (e.apply_symm_apply χ) (Multiplicative.ofAdd t₀)
        exact h.symm
      rw [hχ_eq, Real.fourierChar_apply',
        Circle.mem_centeredArc (by linarith [Real.pi_pos])] at harc
      have hangle : |2 * π * -(a * t₀)| = π / 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_pos (show 0 < t₀ by positivity)]
        dsimp only [t₀]
        field_simp [ha_pos.ne']
        norm_num
      have harg_eq : Complex.arg ((Circle.exp (2 * π * -(a * t₀)) : Circle) : ℂ) =
          2 * π * -(a * t₀) :=
        Circle.arg_exp (by linarith [neg_le_of_abs_le hangle.le, Real.pi_pos])
          (by linarith [le_of_abs_le hangle.le, Real.pi_pos])
      rw [harg_eq, hangle] at harc
      exact lt_irrefl _ harc }

@[simp] theorem realPontryaginEquiv_apply (a x : Multiplicative ℝ) :
    realPontryaginEquiv a x = Real.fourierChar (-(a.toAdd * x.toAdd)) := by
  rfl

/-- The canonical Pontryagin duality character homomorphism
$\mathbb{C} \to \widehat{\mathbb{C}}$, sending $a$ to $x \mapsto e^{-4\pi i\,\mathrm{Re}(ax)}$. -/
noncomputable def complexDualityCharacter :
    Multiplicative ℂ →ₜ* PontryaginDual (Multiplicative ℂ) where
  toFun a :=
    { toFun := fun x ↦ Real.fourierChar (-2 * (a.toAdd * x.toAdd).re)
      map_one' := by change Real.fourierChar (-2 * (a.toAdd * 0).re) = 1; simp
      map_mul' := fun x y ↦ by
        change Real.fourierChar (-2 * (a.toAdd * (x.toAdd + y.toAdd)).re) =
          Real.fourierChar (-2 * (a.toAdd * x.toAdd).re) *
            Real.fourierChar (-2 * (a.toAdd * y.toAdd).re)
        rw [mul_add, Complex.add_re, mul_add, Real.fourierChar.map_add_eq_mul]
      continuous_toFun := Real.continuous_fourierChar.comp <| continuous_const.mul <|
        Complex.continuous_re.comp (continuous_const.mul continuous_toAdd) }
  map_one' := PontryaginDual.ext fun x ↦ by
    change Real.fourierChar (-2 * (0 * x.toAdd).re) = 1; simp
  map_mul' a b := PontryaginDual.ext fun x ↦ by
    change Real.fourierChar (-2 * ((a.toAdd + b.toAdd) * x.toAdd).re) =
      Real.fourierChar (-2 * (a.toAdd * x.toAdd).re) *
        Real.fourierChar (-2 * (b.toAdd * x.toAdd).re)
    rw [add_mul, Complex.add_re, mul_add, Real.fourierChar.map_add_eq_mul]
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    Real.continuous_fourierChar.comp <| continuous_const.mul <|
      Complex.continuous_re.comp
        ((continuous_toAdd.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd))

@[simp] theorem complexDualityCharacter_apply (a x : Multiplicative ℂ) :
    complexDualityCharacter a x = Real.fourierChar (-2 * (a.toAdd * x.toAdd).re) := by
  rfl

/-- **Complex Pontryagin self-duality:** topological group isomorphism
$\mathbb{C} \simeq \widehat{\mathbb{C}}$ induced by
$a \mapsto (x \mapsto e^{-4\pi i\,\mathrm{Re}(ax)})$. -/
noncomputable def complexPontryaginEquiv :
    Multiplicative ℂ ≃ₜ* PontryaginDual (Multiplicative ℂ) :=
  let ι₁ : Multiplicative ℝ →ₜ* Multiplicative ℂ :=
    mulOfAddHom
      { toFun := fun t : ℝ ↦ (t : ℂ)
        map_zero' := Complex.ofReal_zero
        map_add' := Complex.ofReal_add }
      Complex.continuous_ofReal
  let ι₂ : Multiplicative ℝ →ₜ* Multiplicative ℂ :=
    mulOfAddHom
      { toFun := fun t : ℝ ↦ (t : ℂ) * Complex.I
        map_zero' := by simp
        map_add' := fun x y ↦ by push_cast; ring }
      (Complex.continuous_ofReal.mul continuous_const)
  let inv : PontryaginDual (Multiplicative ℂ) → Multiplicative ℂ := fun χ ↦
    Multiplicative.ofAdd
      ⟨(realPontryaginEquiv.symm (PontryaginDual.map ι₁ χ)).toAdd / 2,
       -(realPontryaginEquiv.symm (PontryaginDual.map ι₂ χ)).toAdd / 2⟩
  { toFun := complexDualityCharacter
    invFun := inv
    left_inv := fun a ↦ by
      have h1 : PontryaginDual.map ι₁ (complexDualityCharacter a) =
          realPontryaginEquiv (Multiplicative.ofAdd (2 * a.toAdd.re)) :=
        PontryaginDual.ext fun t ↦ by
          rw [PontryaginDual.map_apply, realPontryaginEquiv_apply, toAdd_ofAdd,
            complexDualityCharacter_apply]
          change Real.fourierChar (-2 * (a.toAdd * (t.toAdd : ℂ)).re) =
            Real.fourierChar (-(2 * a.toAdd.re * t.toAdd))
          congr 1; simp [Complex.mul_re]; ring
      have h2 : PontryaginDual.map ι₂ (complexDualityCharacter a) =
          realPontryaginEquiv (Multiplicative.ofAdd (-(2 * a.toAdd.im))) :=
        PontryaginDual.ext fun t ↦ by
          rw [PontryaginDual.map_apply, realPontryaginEquiv_apply, toAdd_ofAdd,
            complexDualityCharacter_apply]
          change Real.fourierChar (-2 * (a.toAdd * ((t.toAdd : ℂ) * Complex.I)).re) =
            Real.fourierChar (-(-(2 * a.toAdd.im) * t.toAdd))
          congr 1; simp [Complex.mul_re]; ring
      refine Multiplicative.toAdd.injective (Complex.ext ?_ ?_)
      · change
          (realPontryaginEquiv.symm (PontryaginDual.map ι₁ (complexDualityCharacter a))).toAdd / 2 =
            a.toAdd.re
        rw [h1, realPontryaginEquiv.symm_apply_apply]; change 2 * a.toAdd.re / 2 = a.toAdd.re; ring
      · change
          -(realPontryaginEquiv.symm (PontryaginDual.map ι₂ (complexDualityCharacter a))).toAdd /
            2 = a.toAdd.im
        rw [h2, realPontryaginEquiv.symm_apply_apply]
        change -(-(2 * a.toAdd.im)) / 2 = a.toAdd.im; ring
    right_inv := fun χ ↦ PontryaginDual.ext fun z ↦ by
      set u : ℝ := (realPontryaginEquiv.symm (PontryaginDual.map ι₁ χ)).toAdd
      set v : ℝ := (realPontryaginEquiv.symm (PontryaginDual.map ι₂ χ)).toAdd
      have hu : ∀ t : ℝ, Real.fourierChar (-(u * t)) =
          χ (Multiplicative.ofAdd (t : ℂ)) := fun t ↦ by
        have h := DFunLike.congr_fun
          (realPontryaginEquiv.apply_symm_apply (PontryaginDual.map ι₁ χ)) (Multiplicative.ofAdd t)
        rw [realPontryaginEquiv_apply, toAdd_ofAdd] at h
        exact h
      have hv : ∀ t : ℝ, Real.fourierChar (-(v * t)) =
          χ (Multiplicative.ofAdd ((t : ℂ) * Complex.I)) := fun t ↦ by
        have h := DFunLike.congr_fun
          (realPontryaginEquiv.apply_symm_apply (PontryaginDual.map ι₂ χ)) (Multiplicative.ofAdd t)
        rw [realPontryaginEquiv_apply, toAdd_ofAdd] at h
        exact h
      have hz_split : z = Multiplicative.ofAdd (z.toAdd.re : ℂ) *
          Multiplicative.ofAdd ((z.toAdd.im : ℂ) * Complex.I) := by
        rw [← ofAdd_add, Complex.re_add_im]; rfl
      conv_rhs => rw [hz_split, map_mul]
      rw [← hu z.toAdd.re, ← hv z.toAdd.im, ← Real.fourierChar.map_add_eq_mul]
      change Real.fourierChar (-2 * ((⟨u / 2, -v / 2⟩ : ℂ) * z.toAdd).re) = _
      congr 1; simp [Complex.mul_re]; ring
    map_mul' := map_mul complexDualityCharacter
    continuous_toFun := complexDualityCharacter.continuous
    continuous_invFun := by
      have hc1 : Continuous fun χ : PontryaginDual (Multiplicative ℂ) ↦
          (realPontryaginEquiv.symm (PontryaginDual.map ι₁ χ)).toAdd / 2 :=
        (continuous_toAdd.comp (realPontryaginEquiv.symm.continuous.comp
          (PontryaginDual.map ι₁).continuous)).div_const 2
      have hc2 : Continuous fun χ : PontryaginDual (Multiplicative ℂ) ↦
          -(realPontryaginEquiv.symm (PontryaginDual.map ι₂ χ)).toAdd / 2 :=
        ((continuous_toAdd.comp (realPontryaginEquiv.symm.continuous.comp
          (PontryaginDual.map ι₂).continuous)).neg).div_const 2
      have hmk : Continuous fun χ : PontryaginDual (Multiplicative ℂ) ↦
          (⟨(realPontryaginEquiv.symm (PontryaginDual.map ι₁ χ)).toAdd / 2,
            -(realPontryaginEquiv.symm (PontryaginDual.map ι₂ χ)).toAdd / 2⟩ : ℂ) :=
        (Complex.equivRealProdCLM.toHomeomorph.isInducing).continuous_iff.mpr (hc1.prodMk hc2)
      exact continuous_ofAdd.comp hmk }

@[simp] theorem complexPontryaginEquiv_apply (a x : Multiplicative ℂ) :
    complexPontryaginEquiv a x = Real.fourierChar (-2 * (a.toAdd * x.toAdd).re) := by
  rfl

end RealComplexDuality

/-! ### Archimedean Local Pontryagin Self-Duality -/

section ArchimedeanLocalDuality

variable {F : Type*} [Field F]

/-- The canonical Pontryagin duality homomorphism at an infinite place $w$, sending
$a \in F_w$ to the character $y \mapsto \psi_w(a y)$. -/
noncomputable def localInfiniteDualityCharacter (w : InfinitePlace F) :
    Multiplicative w.Completion →ₜ* PontryaginDual (Multiplicative w.Completion) where
  toFun a :=
    { toFun := fun y ↦ ⟨localInfiniteStdAddChar w (a.toAdd * y.toAdd),
        mem_sphere_zero_iff_norm.mpr (norm_localInfiniteStdAddChar w _)⟩
      map_one' := Subtype.ext (by simp [AddChar.map_zero_eq_one])
      map_mul' := fun y z ↦ Subtype.ext (by
        change localInfiniteStdAddChar w (a.toAdd * (y.toAdd + z.toAdd)) = _
        rw [mul_add, AddChar.map_add_eq_mul]; rfl)
      continuous_toFun := ((continuous_localInfiniteStdAddChar w).comp
        (continuous_const.mul continuous_toAdd)).subtype_mk _ }
  map_one' := PontryaginDual.ext fun y ↦ Subtype.ext
    (show localInfiniteStdAddChar w (0 * y.toAdd) = 1 by rw [zero_mul, AddChar.map_zero_eq_one])
  map_mul' a b := PontryaginDual.ext fun y ↦ Subtype.ext (by
    change localInfiniteStdAddChar w ((a.toAdd + b.toAdd) * y.toAdd) =
      localInfiniteStdAddChar w (a.toAdd * y.toAdd) *
        localInfiniteStdAddChar w (b.toAdd * y.toAdd)
    rw [add_mul, AddChar.map_add_eq_mul])
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    ((continuous_localInfiniteStdAddChar w).comp
      ((continuous_toAdd.comp continuous_fst).mul
        (continuous_toAdd.comp continuous_snd))).subtype_mk _

@[simp] theorem coe_localInfiniteDualityCharacter_apply (w : InfinitePlace F)
    (a y : Multiplicative w.Completion) :
    (localInfiniteDualityCharacter w a y : ℂ) = localInfiniteStdAddChar w (a.toAdd * y.toAdd) := by
  rfl

private noncomputable def continuousMulEquivOfRingEquiv {A B : Type*}
    [Ring A] [Ring B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃+* B) (h1 : Continuous e) (h2 : Continuous e.symm) :
    Multiplicative A ≃ₜ* Multiplicative B where
  toFun a := Multiplicative.ofAdd (e a.toAdd)
  invFun b := Multiplicative.ofAdd (e.symm b.toAdd)
  left_inv a := by change Multiplicative.ofAdd (e.symm (e a.toAdd)) = a; simp
  right_inv b := by change Multiplicative.ofAdd (e (e.symm b.toAdd)) = b; simp
  map_mul' a b := by
    change Multiplicative.ofAdd (e (a.toAdd + b.toAdd)) =
      Multiplicative.ofAdd (e a.toAdd + e b.toAdd)
    rw [map_add]
  continuous_toFun := continuous_ofAdd.comp (h1.comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (h2.comp continuous_toAdd)

private noncomputable def continuousMonoidHomOfEquiv {A B : Type*}
    [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ* B) : A →ₜ* B where
  toFun := e
  map_one' := map_one e
  map_mul' := map_mul e
  continuous_toFun := e.continuous

private noncomputable def pontryaginDualCongr {A B : Type*}
    [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ* B) : PontryaginDual B ≃ₜ* PontryaginDual A where
  toFun := PontryaginDual.map (continuousMonoidHomOfEquiv e)
  invFun := PontryaginDual.map (continuousMonoidHomOfEquiv e.symm)
  left_inv χ := PontryaginDual.ext fun b ↦ by
    change χ (e (e.symm b)) = χ b; rw [e.apply_symm_apply]
  right_inv χ := PontryaginDual.ext fun a ↦ by
    change χ (e.symm (e a)) = χ a; rw [e.symm_apply_apply]
  map_mul' _ _ := rfl
  continuous_toFun := (PontryaginDual.map (continuousMonoidHomOfEquiv e)).continuous
  continuous_invFun := (PontryaginDual.map (continuousMonoidHomOfEquiv e.symm)).continuous

/-- **Archimedean local Pontryagin self-duality:** for every infinite place $w$ of $F$,
`localInfiniteDualityCharacter w` is a topological group isomorphism
$F_w \simeq \widehat{F_w}$. -/
noncomputable def localInfinitePontryaginEquiv (w : InfinitePlace F) :
    Multiplicative w.Completion ≃ₜ* PontryaginDual (Multiplicative w.Completion) :=
  let _ := Classical.dec w.IsReal
  if hw : w.IsReal then
    let eR : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let iR := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let eM : Multiplicative w.Completion ≃ₜ* Multiplicative ℝ :=
      continuousMulEquivOfRingEquiv eR iR.continuous iR.symm.continuous
    (eM.trans realPontryaginEquiv).trans (pontryaginDualCongr eM)
  else
    have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let eC : w.Completion ≃+* ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
    let iC := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc
    let eM : Multiplicative w.Completion ≃ₜ* Multiplicative ℂ :=
      continuousMulEquivOfRingEquiv eC iC.continuous iC.symm.continuous
    (eM.trans complexPontryaginEquiv).trans (pontryaginDualCongr eM)

/-- Underlying homomorphism formula for `localInfinitePontryaginEquiv w`. -/
theorem localInfinitePontryaginEquiv_toFun (w : InfinitePlace F)
    (a : Multiplicative w.Completion) :
    localInfinitePontryaginEquiv w a = localInfiniteDualityCharacter w a := by
  by_cases hw : w.IsReal
  · refine PontryaginDual.ext fun y ↦ Subtype.ext ?_
    rw [coe_localInfiniteDualityCharacter_apply, localInfiniteStdAddChar_apply_of_isReal hw]
    dsimp only [localInfinitePontryaginEquiv]
    simp only [hw, ↓reduceDIte, ContinuousMulEquiv.trans_apply]
    change ((realPontryaginEquiv (Multiplicative.ofAdd
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw a.toAdd))
      (Multiplicative.ofAdd
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw y.toAdd)) : Circle) : ℂ) = _
    rw [realPontryaginEquiv_apply, toAdd_ofAdd, toAdd_ofAdd, ← map_mul]
    rfl
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    refine PontryaginDual.ext fun y ↦ Subtype.ext ?_
    rw [coe_localInfiniteDualityCharacter_apply, localInfiniteStdAddChar_apply_of_isComplex hwc]
    dsimp only [localInfinitePontryaginEquiv]
    simp only [hw, ↓reduceDIte, ContinuousMulEquiv.trans_apply]
    change ((complexPontryaginEquiv (Multiplicative.ofAdd
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc a.toAdd))
      (Multiplicative.ofAdd
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc y.toAdd)) : Circle) : ℂ) = _
    rw [complexPontryaginEquiv_apply, toAdd_ofAdd, toAdd_ofAdd, ← map_mul]
    rfl

@[simp] theorem coe_localInfinitePontryaginEquiv_apply (w : InfinitePlace F)
    (a y : Multiplicative w.Completion) :
    (localInfinitePontryaginEquiv w a y : ℂ) = localInfiniteStdAddChar w (a.toAdd * y.toAdd) := by
  rw [localInfinitePontryaginEquiv_toFun]; rfl

end ArchimedeanLocalDuality

/-! ### Non-Archimedean Local Pontryagin Self-Duality -/

section NonArchimedeanLocalDuality

variable {F : Type*} [Field F] [NumberField F]

/-- The canonical Pontryagin duality homomorphism at a finite place $v$, sending
$a \in F_v$ to the character $y \mapsto \psi_v(a y)$. -/
noncomputable def localFiniteDualityCharacter (v : HeightOneSpectrum (𝓞 F)) :
    Multiplicative (v.adicCompletion F) →ₜ* PontryaginDual (Multiplicative (v.adicCompletion F))
    where
  toFun a :=
    { toFun := fun y ↦ ⟨localFiniteStdAddChar v (a.toAdd * y.toAdd),
        mem_sphere_zero_iff_norm.mpr (norm_localFiniteStdAddChar v _)⟩
      map_one' := Subtype.ext (by simp [AddChar.map_zero_eq_one])
      map_mul' := fun y z ↦ Subtype.ext (by
        change localFiniteStdAddChar v (a.toAdd * (y.toAdd + z.toAdd)) = _
        rw [mul_add, AddChar.map_add_eq_mul]; rfl)
      continuous_toFun := ((continuous_localFiniteStdAddChar v).comp
        (continuous_const.mul continuous_toAdd)).subtype_mk _ }
  map_one' := PontryaginDual.ext fun y ↦ Subtype.ext
    (show localFiniteStdAddChar v (0 * y.toAdd) = 1 by rw [zero_mul, AddChar.map_zero_eq_one])
  map_mul' a b := PontryaginDual.ext fun y ↦ Subtype.ext (by
    change localFiniteStdAddChar v ((a.toAdd + b.toAdd) * y.toAdd) =
      localFiniteStdAddChar v (a.toAdd * y.toAdd) *
        localFiniteStdAddChar v (b.toAdd * y.toAdd)
    rw [add_mul, AddChar.map_add_eq_mul])
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    ((continuous_localFiniteStdAddChar v).comp
      ((continuous_toAdd.comp continuous_fst).mul
        (continuous_toAdd.comp continuous_snd))).subtype_mk _

@[simp] theorem coe_localFiniteDualityCharacter_apply (v : HeightOneSpectrum (𝓞 F))
    (a y : Multiplicative (v.adicCompletion F)) :
    (localFiniteDualityCharacter v a y : ℂ) = localFiniteStdAddChar v (a.toAdd * y.toAdd) := by
  rfl

private lemma exists_valuationBall_subset_nhds_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, valuationBall K n ⊆ U := by
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hpre : e ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) := by
    refine e.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [e] using hU
  obtain ⟨n, hn⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hpre
  refine ⟨n, fun x hx ↦ ?_⟩
  have h1 := hn (mem_localLatticeBox_iff.mpr fun _ ↦ hx)
  simpa [e] using h1

private lemma isOpen_valuationBall_local {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℤ) :
    IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

private lemma isCompact_valuationBall_local {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℤ) :
    IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma valuationBall_mono_local {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m n : ℤ} (h : m ≤ n) :
    valuationBall K n ⊆ valuationBall K m :=
  fun _ hx ↦ hx.imp id (WithZero.exp_le_exp.mpr h).trans

private lemma mem_valuationBall_smul_zpow_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (m n : ℤ) (x : K) :
    ((ϖ ^ m : Kˣ) : K) * x ∈ valuationBall K (m + n) ↔ x ∈ valuationBall K n := by
  have hmem (k : ℤ) (y : K) :
      y ∈ valuationBall K k ↔ ∃ u ∈ (𝒪[K] : Set K), ((ϖ ^ k : Kˣ) : K) * u = y := by
    rw [valuationBall_eq_smul_integer hϖ k, Set.mem_smul_set]; rfl
  rw [hmem (m + n), hmem n]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, ?_⟩⟩
  · apply mul_left_cancel₀ (ϖ ^ m : Kˣ).ne_zero
    rw [← heq, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  · rw [← heq, ← mul_assoc, ← Units.val_mul, ← zpow_add]

private lemma localFiniteStdAddChar_mul_eq_one_iff_mem_valuationBall
    (v : HeightOneSpectrum (𝓞 F)) (m : ℤ) (a : v.adicCompletion F) :
    (∀ x ∈ valuationBall (v.adicCompletion F) m, localFiniteStdAddChar v (a * x) = 1) ↔
      a ∈ valuationBall (v.adicCompletion F)
        (-m - (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ)) := by
  let L := v.adicCompletion F
  let d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  have hO : (v.adicCompletionIntegers F : Set L) = (𝒪[L] : Set L) := by
    rw [v.integer_eq_adicCompletionIntegers (K := F)]; rfl
  have hiff : (∀ x ∈ valuationBall L m, localFiniteStdAddChar v (a * x) = 1) ↔
      ∀ u ∈ (v.adicCompletionIntegers F : Set L),
        localFiniteStdAddChar v (u * (((ϖ ^ m : Lˣ) : L) * a)) = 1 := by
    rw [valuationBall_eq_smul_integer hϖ m, hO]
    refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
    · have h1 := h (((ϖ ^ m : Lˣ) : L) * u) ⟨u, hu, rfl⟩
      rwa [show a * (((ϖ ^ m : Lˣ) : L) * u) = u * (((ϖ ^ m : Lˣ) : L) * a) by ring] at h1
    · rcases hx with ⟨u, hu, rfl⟩
      have h1 := h u hu
      rwa [show u * (((ϖ ^ m : Lˣ) : L) * a) = a * (((ϖ ^ m : Lˣ) : L) * u) by ring] at h1
  rw [hiff, forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v]
  have hshift := mem_valuationBall_smul_zpow_iff hϖ m (-m - (d : ℤ)) a
  rwa [show m + (-m - (d : ℤ)) = -(d : ℤ) by ring] at hshift

private lemma localFiniteDualityCharacter_injective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (localFiniteDualityCharacter v) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  refine Multiplicative.toAdd.injective ?_
  change a.toAdd = 0
  by_contra hne
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_valuationBall_localFiniteStdAddChar_ne_one v
  have h := congrArg (Subtype.val : Circle → ℂ)
    (DFunLike.congr_fun ha (Multiplicative.ofAdd (a.toAdd⁻¹ * x₀)))
  rw [coe_localFiniteDualityCharacter_apply, toAdd_ofAdd, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul] at h
  exact hx₀ h

private noncomputable def addCharLift {G : Type*} [AddCommGroup G] (N : AddSubgroup G)
    (ψ : AddChar G ℂ) (hN : ∀ x ∈ N, ψ x = 1) : AddChar (G ⧸ N) ℂ where
  toFun q := Quotient.liftOn' q ψ fun x y h ↦ by
    have hsub : -x + y ∈ N := (QuotientAddGroup.leftRel_apply).mp h
    have h1 := hN (-x + y) hsub
    rw [ψ.map_add_eq_mul, AddChar.map_neg_eq_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  map_zero_eq_one' := ψ.map_zero_eq_one
  map_add_eq_mul' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact ψ.map_add_eq_mul x y

private lemma localFiniteDualityCharacter_surjective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Surjective (localFiniteDualityCharacter v) := by
  classical
  let L := v.adicCompletion F
  let d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  intro χ
  have hpre : (fun x : L ↦ χ (Multiplicative.ofAdd x)) ⁻¹' Circle.centeredArc (π / 2) ∈
      𝓝 (0 : L) := by
    refine (χ.continuous.comp continuous_ofAdd).continuousAt.preimage_mem_nhds ?_
    change Circle.centeredArc (π / 2) ∈ 𝓝 (χ 1)
    rw [map_one]
    exact centeredArc_pi_div_two_mem_nhds_one
  obtain ⟨N, hN⟩ := exists_valuationBall_subset_nhds_zero hpre
  have hχN : ∀ x ∈ valuationBallAddSubgroup L N, χ (Multiplicative.ofAdd x) = 1 := fun x hx ↦
    eq_one_of_mapsTo_centeredArc_pi_div_two (valuationBallAddSubgroup L N) χ (fun y hy ↦ hN hy) hx
  have happrox (k : ℕ) : ∃ a ∈ valuationBall L (-N - (d : ℤ)),
      ∀ x ∈ valuationBall L (N - (k : ℤ)),
        (χ (Multiplicative.ofAdd x) : ℂ) = localFiniteStdAddChar v (a * x) := by
    let Bbig := valuationBallAddSubgroup L (N - (k : ℤ))
    let Bsmall := (valuationBallAddSubgroup L N).addSubgroupOf Bbig
    let Q := Bbig ⧸ Bsmall
    let Abig := valuationBallAddSubgroup L (-N - (d : ℤ))
    let Asmall := (valuationBallAddSubgroup L ((k : ℤ) - N - (d : ℤ))).addSubgroupOf Abig
    let R := Abig ⧸ Asmall
    have _ : CompactSpace Bbig := isCompact_iff_compactSpace.mp (isCompact_valuationBall_local _)
    have _ : CompactSpace Q := inferInstance
    have hBsmall_open : IsOpen (Bsmall : Set Bbig) :=
      (isOpen_valuationBall_local N).preimage continuous_subtype_val
    have _ : DiscreteTopology Q := by
      rw [discreteTopology_iff_isOpen_singleton_zero,
        ← (QuotientAddGroup.isQuotientMap_mk Bsmall).isOpen_preimage]
      convert hBsmall_open using 1
      ext x; simp [QuotientAddGroup.eq_zero_iff]
    have _ : Finite Q := finite_of_compact_of_discrete
    let _ : Fintype Q := Fintype.ofFinite Q
    let s : ℤ := (k : ℤ) - 2 * N - (d : ℤ)
    have h_ab : ∀ x : Bbig, ((ϖ ^ s : Lˣ) : L) * (x : L) ∈ Abig := fun x ↦ by
      have hx := (mem_valuationBall_smul_zpow_iff hϖ s (N - (k : ℤ)) (x : L)).mpr x.2
      rwa [show s + (N - (k : ℤ)) = -N - (d : ℤ) by dsimp only [s]; ring] at hx
    have h_ba : ∀ a : Abig, ((ϖ ^ (-s) : Lˣ) : L) * (a : L) ∈ Bbig := fun a ↦ by
      have ha := (mem_valuationBall_smul_zpow_iff hϖ (-s) (-N - (d : ℤ)) (a : L)).mpr a.2
      rwa [show -s + (-N - (d : ℤ)) = N - (k : ℤ) by dsimp only [s]; ring] at ha
    let eBA : Bbig ≃+ Abig :=
      { toFun := fun x ↦ ⟨((ϖ ^ s : Lˣ) : L) * (x : L), h_ab x⟩
        invFun := fun a ↦ ⟨((ϖ ^ (-s) : Lˣ) : L) * (a : L), h_ba a⟩
        left_inv := fun x ↦ Subtype.ext (by
          change ((ϖ ^ (-s) : Lˣ) : L) * (((ϖ ^ s : Lˣ) : L) * (x : L)) = (x : L)
          rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
            one_mul])
        right_inv := fun a ↦ Subtype.ext (by
          change ((ϖ ^ s : Lˣ) : L) * (((ϖ ^ (-s) : Lˣ) : L) * (a : L)) = (a : L)
          rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
            one_mul])
        map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _) }
    have hsub_map : Bsmall.map eBA.toAddMonoidHom = Asmall := by
      ext a
      refine ⟨fun ⟨x, hx, hxa⟩ ↦ ?_, fun ha ↦ ⟨eBA.symm a, ?_, eBA.apply_symm_apply a⟩⟩
      · have h1 := (mem_valuationBall_smul_zpow_iff hϖ s N (x : L)).mpr hx
        rw [show s + N = (k : ℤ) - N - (d : ℤ) by dsimp only [s]; ring] at h1
        change (a : L) ∈ valuationBall L ((k : ℤ) - N - (d : ℤ))
        have hval : (a : L) = ((ϖ ^ s : Lˣ) : L) * (x : L) := congrArg Subtype.val hxa.symm
        rwa [hval]
      · have h1 := (mem_valuationBall_smul_zpow_iff hϖ (-s) ((k : ℤ) - N - (d : ℤ)) (a : L)).mpr ha
        rw [show -s + ((k : ℤ) - N - (d : ℤ)) = N by dsimp only [s]; ring] at h1
        exact h1
    let eQR : Q ≃+ R := QuotientAddGroup.congr Bsmall Asmall eBA hsub_map
    let _ : Fintype R := Fintype.ofEquiv Q eQR
    have hcard_R : Fintype.card R = Fintype.card Q := (Fintype.card_congr eQR).symm
    let mkChar (a : Abig) : AddChar Q ℂ :=
      addCharLift Bsmall
        { toFun := fun x : Bbig ↦ localFiniteStdAddChar v ((a : L) * (x : L))
          map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
          map_add_eq_mul' := fun x y ↦ by
            change localFiniteStdAddChar v ((a : L) * ((x : L) + (y : L))) = _
            rw [mul_add, AddChar.map_add_eq_mul] }
        fun x hx ↦ by
          change localFiniteStdAddChar v ((a : L) * (x : L)) = 1
          have hmem : (a : L) * (x : L) ∈ valuationBall L (-(d : ℤ)) := by
            have hm := mul_mem_valuationBall a.2 hx
            rwa [show -N - (d : ℤ) + N = -(d : ℤ) by ring] at hm
          exact localFiniteStdAddChar_eq_one_of_mem_valuationBall v _ hmem
    let Φ : R → AddChar Q ℂ := fun r ↦
      Quotient.liftOn' r mkChar fun a b hab ↦ by
        have hsub : -a + b ∈ Asmall := (QuotientAddGroup.leftRel_apply).mp hab
        ext q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hmem : ((-a + b : Abig) : L) * (x : L) ∈ valuationBall L (-(d : ℤ)) := by
          have hm := mul_mem_valuationBall hsub x.2
          rwa [show (k : ℤ) - N - (d : ℤ) + (N - (k : ℤ)) = -(d : ℤ) by ring] at hm
        have h1 : localFiniteStdAddChar v (((-a + b : Abig) : L) * (x : L)) = 1 :=
          localFiniteStdAddChar_eq_one_of_mem_valuationBall v _ hmem
        change localFiniteStdAddChar v ((a : L) * (x : L)) =
          localFiniteStdAddChar v ((b : L) * (x : L))
        have h2 : ((-a + b : Abig) : L) * (x : L) = -((a : L) * (x : L)) + (b : L) * (x : L) := by
          push_cast; ring
        rw [h2, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at h1
        exact eq_of_inv_mul_eq_one h1
    have hΦ_inj : Function.Injective Φ := by
      intro r₁ r₂ hr
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective r₁
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective r₂
      rw [QuotientAddGroup.eq]
      have htriv : ∀ x ∈ valuationBall L (N - (k : ℤ)),
          localFiniteStdAddChar v (((-a + b : Abig) : L) * x) = 1 := fun x hx ↦ by
        have hq := DFunLike.congr_fun hr (QuotientAddGroup.mk ⟨x, hx⟩)
        change localFiniteStdAddChar v ((a : L) * x) =
          localFiniteStdAddChar v ((b : L) * x) at hq
        have h2 : ((-a + b : Abig) : L) * x = -((a : L) * x) + (b : L) * x := by
          push_cast; ring
        have hne0 : localFiniteStdAddChar v ((b : L) * x) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [norm_localFiniteStdAddChar]; exact one_ne_zero)
        rw [h2, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hq, inv_mul_cancel₀ hne0]
      have hmem := (localFiniteStdAddChar_mul_eq_one_iff_mem_valuationBall v (N - (k : ℤ))
        ((-a + b : Abig) : L)).mp htriv
      rwa [show -(N - (k : ℤ)) - (d : ℤ) = (k : ℤ) - N - (d : ℤ) by ring] at hmem
    have hΦ_surj : Function.Surjective Φ :=
      ((Fintype.bijective_iff_injective_and_card Φ).mpr
        ⟨hΦ_inj, by rw [hcard_R, AddChar.card_eq]⟩).2
    let χQ : AddChar Q ℂ :=
      addCharLift Bsmall
        { toFun := fun x : Bbig ↦ (χ (Multiplicative.ofAdd (x : L)) : ℂ)
          map_zero_eq_one' := by change (χ 1 : ℂ) = 1; simp
          map_add_eq_mul' := fun x y ↦ by
            change (χ (Multiplicative.ofAdd ((x : L) + (y : L))) : ℂ) = _
            rw [ofAdd_add, map_mul, Circle.coe_mul] }
        fun x hx ↦ by
          change (χ (Multiplicative.ofAdd (x : L)) : ℂ) = 1
          rw [hχN x.1 hx]; rfl
    obtain ⟨r, hr⟩ := hΦ_surj χQ
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective r
    refine ⟨a.1, a.2, fun x hx ↦ ?_⟩
    exact (DFunLike.congr_fun hr (QuotientAddGroup.mk ⟨x, hx⟩)).symm
  choose aseq haseq_mem haseq_eq using happrox
  have hcomp : IsCompact (valuationBall L (-N - (d : ℤ))) := isCompact_valuationBall_local _
  have hle : Filter.map aseq Filter.atTop ≤ Filter.principal (valuationBall L (-N - (d : ℤ))) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall haseq_mem)
  obtain ⟨a, _, ha_cl⟩ := hcomp.exists_clusterPt hle
  refine ⟨Multiplicative.ofAdd a, PontryaginDual.ext fun x ↦ Subtype.ext ?_⟩
  rw [coe_localFiniteDualityCharacter_apply, toAdd_ofAdd]
  obtain ⟨n, hn⟩ := exists_mem_localLatticeBox (d := 1) (fun _ ↦ x.toAdd)
  have hx_n : x.toAdd ∈ valuationBall L n := mem_localLatticeBox_iff.mp hn 0
  let k₀ : ℕ := (N - n).toNat
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      localFiniteStdAddChar v (aseq k * x.toAdd) = (χ x : ℂ) := by
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    have hle_n : N - (k : ℤ) ≤ n := by omega
    exact (haseq_eq k x.toAdd (valuationBall_mono_local hle_n hx_n)).symm
  have hcont : Continuous fun y : L ↦ localFiniteStdAddChar v (y * x.toAdd) :=
    (continuous_localFiniteStdAddChar v).comp (continuous_id.mul continuous_const)
  have hcl_img : ClusterPt (localFiniteStdAddChar v (a * x.toAdd))
      (Filter.map (fun k : ℕ ↦ localFiniteStdAddChar v (aseq k * x.toAdd)) Filter.atTop) := by
    have h1 := ha_cl.map hcont.continuousAt tendsto_map
    rwa [Filter.map_map] at h1
  have htend : Tendsto (fun k : ℕ ↦ localFiniteStdAddChar v (aseq k * x.toAdd)) Filter.atTop
      (𝓝 (χ x : ℂ)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact eq_of_nhds_neBot (hcl_img.mono htend)

/-- **Non-Archimedean local Pontryagin self-duality:** for every finite place $v$ of $F$,
`localFiniteDualityCharacter v` is a topological group isomorphism
$F_v \simeq \widehat{F_v}$. -/
noncomputable def localFinitePontryaginEquiv (v : HeightOneSpectrum (𝓞 F)) :
    Multiplicative (v.adicCompletion F) ≃ₜ*
      PontryaginDual (Multiplicative (v.adicCompletion F)) :=
  let L := v.adicCompletion F
  let d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  let e : Multiplicative L ≃* PontryaginDual (Multiplicative L) :=
    MulEquiv.ofBijective (localFiniteDualityCharacter v).toMonoidHom
      ⟨localFiniteDualityCharacter_injective v, localFiniteDualityCharacter_surjective v⟩
  { toMulEquiv := e
    continuous_toFun := (localFiniteDualityCharacter v).continuous
    continuous_invFun := continuous_mulEquiv_symm_of_continuousAt_one e <| by
      rw [ContinuousAt, map_one, Filter.tendsto_def]
      intro U hU
      have hU0 : (Multiplicative.ofAdd : L → Multiplicative L) ⁻¹' U ∈ 𝓝 (0 : L) :=
        continuous_ofAdd.continuousAt.preimage_mem_nhds hU
      obtain ⟨k, hk⟩ := exists_valuationBall_subset_nhds_zero hU0
      let K : Set (Multiplicative L) := Multiplicative.ofAdd '' valuationBall L (-k - (d : ℤ))
      have hK_comp : IsCompact K := (isCompact_valuationBall_local _).image continuous_ofAdd
      let W : Set (PontryaginDual (Multiplicative L)) :=
        {χ | Set.MapsTo χ K (Circle.centeredArc (π / 2))}
      have hW_open : IsOpen W := isOpen_mapsTo_centeredArc hK_comp
      have h1W : (1 : PontryaginDual (Multiplicative L)) ∈ W :=
        fun _ _ ↦ mem_centeredArc_pi_div_two_one
      refine Filter.mem_of_superset (hW_open.mem_nhds h1W) fun χ hχ ↦ ?_
      have htriv : ∀ x ∈ valuationBall L (-k - (d : ℤ)),
          localFiniteStdAddChar v ((e.symm χ).toAdd * x) = 1 := fun x hx ↦ by
        have h1 := eq_one_of_mapsTo_centeredArc_pi_div_two
          (valuationBallAddSubgroup L (-k - (d : ℤ))) χ (fun y hy ↦ hχ ⟨y, hy, rfl⟩) hx
        have heq := DFunLike.congr_fun (e.apply_symm_apply χ) (Multiplicative.ofAdd x)
        exact congrArg (Subtype.val : Circle → ℂ) (heq.trans h1)
      have hmem := (localFiniteStdAddChar_mul_eq_one_iff_mem_valuationBall v (-k - (d : ℤ))
        (e.symm χ).toAdd).mp htriv
      rw [show -(-k - (d : ℤ)) - (d : ℤ) = k by ring] at hmem
      exact hk hmem }

/-- Underlying homomorphism formula for `localFinitePontryaginEquiv v`. -/
theorem localFinitePontryaginEquiv_toFun (v : HeightOneSpectrum (𝓞 F))
    (a : Multiplicative (v.adicCompletion F)) :
    localFinitePontryaginEquiv v a = localFiniteDualityCharacter v a := by
  rfl

@[simp] theorem coe_localFinitePontryaginEquiv_apply (v : HeightOneSpectrum (𝓞 F))
    (a y : Multiplicative (v.adicCompletion F)) :
    (localFinitePontryaginEquiv v a y : ℂ) = localFiniteStdAddChar v (a.toAdd * y.toAdd) := by
  rfl

end NonArchimedeanLocalDuality

/-! ### $S$-Local Adelic Pontryagin Self-Duality -/

section SLocalPontryaginDuality

variable (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

private noncomputable def sAdeleSingleInfiniteMul (w : InfinitePlace F) :
    Multiplicative w.Completion →ₜ* Multiplicative (sAdeleRing F S) :=
  mulOfAddHom (sAdeleSingleInfinite F S w) (continuous_sAdeleSingleInfinite F S w)

private noncomputable def sAdeleSingleFiniteMul (v : S) :
    Multiplicative (v.1.adicCompletion F) →ₜ* Multiplicative (sAdeleRing F S) :=
  mulOfAddHom (sAdeleSingleFinite F S v) (continuous_sAdeleSingleFinite F S v)

private lemma sAdeleRing_eq_sum_single (y : sAdeleRing F S) :
    y = (∑ w : InfinitePlace F, sAdeleSingleInfinite F S w (y.1 w)) +
      ∑ v : S, sAdeleSingleFinite F S v (y.2 v) := by
  classical
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    change y.1 w =
      (∑ c : InfinitePlace F, (sAdeleSingleInfinite F S c (y.1 c)).1) w +
        (∑ c : S, (sAdeleSingleFinite F S c (y.2 c)).1) w
    rw [Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single w
        (fun w' _ hw' ↦ sAdeleSingleInfinite_fst_of_ne F S (Ne.symm hw') _)
        (fun hw ↦ (hw (Finset.mem_univ w)).elim),
      sAdeleSingleInfinite_fst_same]
    have h0 : ∑ v : S, (sAdeleSingleFinite F S v (y.2 v)).1 w = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [sAdeleSingleFinite_fst]; rfl
    rw [h0, add_zero]
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    change y.2 v =
      (∑ c : InfinitePlace F, (sAdeleSingleInfinite F S c (y.1 c)).2) v +
        (∑ c : S, (sAdeleSingleFinite F S c (y.2 c)).2) v
    rw [Finset.sum_apply, Finset.sum_apply]
    have h0 : ∑ w : InfinitePlace F, (sAdeleSingleInfinite F S w (y.1 w)).2 v = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by rw [sAdeleSingleInfinite_snd]; rfl
    rw [h0, zero_add,
      Finset.sum_eq_single v
        (fun v' _ hv' ↦ sAdeleSingleFinite_snd_of_ne F S (Ne.symm hv') _)
        (fun hv ↦ (hv (Finset.mem_univ v)).elim),
      sAdeleSingleFinite_snd_same]

/-- **$S$-local Pontryagin self-duality:** topological group isomorphism
$\mathbb{A}_{F,S} \simeq \widehat{\mathbb{A}_{F,S}}$ induced by `sDualityCharacter F S`. -/
noncomputable def sAdelePontryaginEquiv :
    Multiplicative (sAdeleRing F S) ≃ₜ* PontryaginDual (Multiplicative (sAdeleRing F S)) :=
  let inv : PontryaginDual (Multiplicative (sAdeleRing F S)) → Multiplicative (sAdeleRing F S) :=
    fun χ ↦ Multiplicative.ofAdd
      (fun w : InfinitePlace F ↦
          ((localInfinitePontryaginEquiv w).symm
            (PontryaginDual.map (sAdeleSingleInfiniteMul F S w) χ)).toAdd,
       fun v : S ↦
          ((localFinitePontryaginEquiv v.1).symm
            (PontryaginDual.map (sAdeleSingleFiniteMul F S v) χ)).toAdd)
  have hright : ∀ χ, sDualityCharacter F S (inv χ) = χ := fun χ ↦ by
    refine PontryaginDual.ext fun y ↦ Subtype.ext ?_
    have hinf (w : InfinitePlace F) (x : w.Completion) :
        localInfiniteStdAddChar w ((inv χ).toAdd.1 w * x) =
          (χ (Multiplicative.ofAdd (sAdeleSingleInfinite F S w x)) : ℂ) := by
      have h := congrArg (Subtype.val : Circle → ℂ) <| DFunLike.congr_fun
        ((localInfinitePontryaginEquiv w).apply_symm_apply
          (PontryaginDual.map (sAdeleSingleInfiniteMul F S w) χ))
        (Multiplicative.ofAdd x)
      rw [coe_localInfinitePontryaginEquiv_apply, toAdd_ofAdd] at h
      exact h
    have hfin (v : S) (x : v.1.adicCompletion F) :
        localFiniteStdAddChar v.1 ((inv χ).toAdd.2 v * x) =
          (χ (Multiplicative.ofAdd (sAdeleSingleFinite F S v x)) : ℂ) := by
      have h := congrArg (Subtype.val : Circle → ℂ) <| DFunLike.congr_fun
        ((localFinitePontryaginEquiv v.1).apply_symm_apply
          (PontryaginDual.map (sAdeleSingleFiniteMul F S v) χ))
        (Multiplicative.ofAdd x)
      rw [coe_localFinitePontryaginEquiv_apply, toAdd_ofAdd] at h
      exact h
    have hχ_split : (χ y : ℂ) =
        (∏ w : InfinitePlace F,
          (χ (Multiplicative.ofAdd (sAdeleSingleInfinite F S w (y.toAdd.1 w))) : ℂ)) *
        ∏ v : S, (χ (Multiplicative.ofAdd (sAdeleSingleFinite F S v (y.toAdd.2 v))) : ℂ) := by
      have hy : y = (∏ w : InfinitePlace F,
            Multiplicative.ofAdd (sAdeleSingleInfinite F S w (y.toAdd.1 w))) *
          ∏ v : S, Multiplicative.ofAdd (sAdeleSingleFinite F S v (y.toAdd.2 v)) := by
        rw [← ofAdd_sum, ← ofAdd_sum, ← ofAdd_add, ← sAdeleRing_eq_sum_single F S y.toAdd]; rfl
      conv_lhs => rw [hy]
      rw [map_mul, map_prod, map_prod, Circle.coe_mul, coe_finset_prod_circle,
        coe_finset_prod_circle]
    rw [coe_sDualityCharacter_apply, sStdAddChar_apply, hχ_split]
    congr 1
    · exact Finset.prod_congr rfl fun w _ ↦ hinf w (y.toAdd.1 w)
    · exact Finset.prod_congr rfl fun v _ ↦ hfin v (y.toAdd.2 v)
  { toFun := sDualityCharacter F S
    invFun := inv
    left_inv := fun a ↦ sDualityCharacter_injective F S (hright (sDualityCharacter F S a))
    right_inv := hright
    map_mul' := map_mul (sDualityCharacter F S)
    continuous_toFun := continuous_sDualityCharacter F S
    continuous_invFun := continuous_ofAdd.comp <|
      (continuous_pi fun w ↦ continuous_toAdd.comp <|
        (localInfinitePontryaginEquiv w).symm.continuous.comp
          (PontryaginDual.map (sAdeleSingleInfiniteMul F S w)).continuous).prodMk
      (continuous_pi fun v ↦ continuous_toAdd.comp <|
        (localFinitePontryaginEquiv v.1).symm.continuous.comp
          (PontryaginDual.map (sAdeleSingleFiniteMul F S v)).continuous) }

/-- Underlying homomorphism formula for `sAdelePontryaginEquiv F S`. -/
theorem sAdelePontryaginEquiv_toFun (a : Multiplicative (sAdeleRing F S)) :
    sAdelePontryaginEquiv F S a = sDualityCharacter F S a := by
  rfl

@[simp] theorem coe_sAdelePontryaginEquiv_apply (a y : Multiplicative (sAdeleRing F S)) :
    (sAdelePontryaginEquiv F S a y : ℂ) = sStdAddChar F S (a.toAdd * y.toAdd) := by
  rfl

/-- The $S$-local Pontryagin duality homomorphism `sDualityCharacter F S` is bijective. -/
theorem sDualityCharacter_bijective : Function.Bijective (sDualityCharacter F S) :=
  (sAdelePontryaginEquiv F S).bijective

end SLocalPontryaginDuality

/-! ### Global Adelic Pontryagin Self-Duality -/

section GlobalPontryaginDuality

variable (F : Type*) [Field F] [NumberField F]

private noncomputable def adeleSingleInfiniteMul (w : InfinitePlace F) :
    Multiplicative w.Completion →ₜ* Multiplicative 𝔸[F] :=
  mulOfAddHom (adeleSingleInfinite F w) (continuous_adeleSingleInfinite F w)

private noncomputable def adeleSingleFiniteMul (v : HeightOneSpectrum (𝓞 F)) :
    Multiplicative (v.adicCompletion F) →ₜ* Multiplicative 𝔸[F] :=
  mulOfAddHom (adeleSingleFinite F v) (continuous_adeleSingleFinite F v)

private lemma adele_dense_finset_sums :
    Dense {a : 𝔸[F] | ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      a = (∑ w : InfinitePlace F, adeleSingleInfinite F w (a.1 w)) +
        ∑ v ∈ T, adeleSingleFinite F v (a.2 v)} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨⟨y₁, y₂⟩, hyU⟩ := hUne
  have hnhds : U ∈ 𝓝 (y₁, y₂) := hU.mem_nhds hyU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hnhds
  have hU₂0 : (y₂ + ·) ⁻¹' U₂ ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 F) F) :=
    (continuous_const_add y₂).continuousAt.preimage_mem_nhds (by rwa [add_zero])
  obtain ⟨I, _, hIn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU₂0
  let T_nonint : Finset (HeightOneSpectrum (𝓞 F)) :=
    (Filter.eventually_cofinite.mp
      (FiniteAdeleRing.cofinite_mem_adicCompletionIntegers y₂)).toFinset
  let T : Finset (HeightOneSpectrum (𝓞 F)) := I ∪ T_nonint
  let yT : 𝔸[F] := (∑ w : InfinitePlace F, adeleSingleInfinite F w (y₁ w)) +
    ∑ v ∈ T, adeleSingleFinite F v (y₂ v)
  have hyT_fst : yT.1 = y₁ := funext fun w ↦ by
    dsimp only [yT]
    rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    change (∑ c : InfinitePlace F, (adeleSingleInfinite F c (y₁ c)).1) w +
      (∑ c ∈ T, (adeleSingleFinite F c (y₂ c)).1) w = y₁ w
    rw [Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single w
        (fun w' _ hw' ↦ adeleSingleInfinite_fst_of_ne F (Ne.symm hw') _)
        (fun hw ↦ (hw (Finset.mem_univ w)).elim),
      adeleSingleInfinite_fst_same]
    have h0 : ∑ v ∈ T, (adeleSingleFinite F v (y₂ v)).1 w = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [adeleSingleFinite_fst]; rfl
    rw [h0, add_zero]
  have hyT_snd (v : HeightOneSpectrum (𝓞 F)) :
      yT.2 v = if v ∈ T then y₂ v else 0 := by
    dsimp only [yT]
    have h1 : ((∑ w : InfinitePlace F, adeleSingleInfinite F w (y₁ w)).2) v = 0 := by
      have hsum : (∑ w : InfinitePlace F, adeleSingleInfinite F w (y₁ w)).2 = 0 := by
        rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun w _ ↦ adeleSingleInfinite_snd F w _
      rw [hsum]; rfl
    have h2 : ((∑ u ∈ T, adeleSingleFinite F u (y₂ u)).2) v = if v ∈ T then y₂ v else 0 := by
      rw [Prod.snd_sum]
      change (∑ u ∈ T, (adeleSingleFinite F u (y₂ u)).2) v = _
      have heval : ∀ (s : Finset (HeightOneSpectrum (𝓞 F)))
          (f : HeightOneSpectrum (𝓞 F) → FiniteAdeleRing (𝓞 F) F),
          (∑ u ∈ s, f u) v = ∑ u ∈ s, f u v := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [heval]
      by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte]
        rw [Finset.sum_eq_single v
            (fun u _ huv ↦ adeleSingleFinite_snd_of_ne F (Ne.symm huv) _)
            (fun h ↦ (h hv).elim), adeleSingleFinite_snd_same]
      · simp only [hv, ↓reduceIte]
        exact Finset.sum_eq_zero fun u hu ↦
          adeleSingleFinite_snd_of_ne F (fun h : v = u ↦ hv (h ▸ hu)) _
    change ((∑ w : InfinitePlace F, adeleSingleInfinite F w (y₁ w)).2) v +
        ((∑ u ∈ T, adeleSingleFinite F u (y₂ u)).2) v = _
    rw [h1, zero_add, h2]
  have hdiff_int : yT.2 - y₂ ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
    FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
      change yT.2 v - y₂ v ∈ v.adicCompletionIntegers F
      rw [hyT_snd v]
      by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte, sub_self]; exact zero_mem _
      · simp only [hv, ↓reduceIte, zero_sub]
        have hyint : y₂ v ∈ v.adicCompletionIntegers F := by
          by_contra hnot
          exact hv (Finset.mem_union_right _
            ((Filter.eventually_cofinite.mp
              (FiniteAdeleRing.cofinite_mem_adicCompletionIntegers y₂)).mem_toFinset.mpr hnot))
        exact neg_mem hyint
  have hyT_U₂ : yT.2 ∈ U₂ := by
    have hmem := hIn (yT.2 - y₂) hdiff_int fun v hv ↦ by
      change Valued.v (yT.2 v - y₂ v) ≤ _
      have hvT : v ∈ T := Finset.mem_union_left _ hv
      rw [hyT_snd v, show (if v ∈ T then y₂ v else 0) = y₂ v by simp [hvT], sub_self, map_zero]
      exact zero_le
    rwa [Set.mem_preimage, add_sub_cancel] at hmem
  refine ⟨yT, hU₁₂ ⟨hyT_fst.symm ▸ mem_of_mem_nhds hU₁, hyT_U₂⟩, T, ?_⟩
  have h1 : ∑ w : InfinitePlace F, adeleSingleInfinite F w (yT.1 w) =
      ∑ w : InfinitePlace F, adeleSingleInfinite F w (y₁ w) := by
    rw [hyT_fst]
  have h2 : ∑ v ∈ T, adeleSingleFinite F v (yT.2 v) =
      ∑ v ∈ T, adeleSingleFinite F v (y₂ v) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [hyT_snd v]; simp [hv]
  rw [h1, h2]

private lemma globalDualityCharacter_surjective :
    Function.Surjective (globalDualityCharacter F) := by
  classical
  intro χ
  let a_inf : InfiniteAdeleRing F := fun w ↦
    ((localInfinitePontryaginEquiv w).symm
      (PontryaginDual.map (adeleSingleInfiniteMul F w) χ)).toAdd
  let a_fin_raw : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦
    ((localFinitePontryaginEquiv v).symm (PontryaginDual.map (adeleSingleFiniteMul F v) χ)).toAdd
  have hfin_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      a_fin_raw v ∈ v.adicCompletionIntegers F := by
    have hcont : Continuous fun b : FiniteAdeleRing (𝓞 F) F ↦ χ (Multiplicative.ofAdd (0, b)) :=
      χ.continuous.comp (continuous_ofAdd.comp (continuous_const.prodMk continuous_id))
    have hpre : (fun b : FiniteAdeleRing (𝓞 F) F ↦ χ (Multiplicative.ofAdd (0, b))) ⁻¹'
        Circle.centeredArc (π / 2) ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 F) F) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      change Circle.centeredArc (π / 2) ∈ 𝓝 (χ 1)
      rw [map_one]; exact centeredArc_pi_div_two_mem_nhds_one
    obtain ⟨I, n, hIn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hpre
    have hnotI : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ I :=
      Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hnotI, eventually_localDifferentNorm_eq_one F] with v hvI hdiff1
    have hmult0 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 :=
      (localDifferentNorm_eq_one_iff v).mp hdiff1
    have htriv : ∀ x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
        localFiniteStdAddChar v (x * a_fin_raw v) = 1 := fun x hx ↦ by
      have harc : ∀ u ∈ (v.adicCompletionIntegers F).toAddSubgroup,
          PontryaginDual.map (adeleSingleFiniteMul F v) χ (Multiplicative.ofAdd u) ∈
            Circle.centeredArc (π / 2) := fun u hu ↦ by
        change χ (Multiplicative.ofAdd (adeleSingleFinite F v u)) ∈ Circle.centeredArc (π / 2)
        have hmem_int : (adeleSingleFinite F v u).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
          FiniteAdeleRing.mem_integralAdeles.mpr fun v' ↦ by
            by_cases h : v' = v
            · subst h; rw [adeleSingleFinite_snd_same]; exact hu
            · rw [adeleSingleFinite_snd_of_ne F h]; exact zero_mem _
        have hmem_I : ∀ v' ∈ I,
            Valued.v ((adeleSingleFinite F v u).2 v') ≤ WithZero.exp (-(n v' : ℤ)) :=
          fun v' hv' ↦ by
            have hne : v' ≠ v := fun h ↦ hvI (h ▸ hv')
            rw [adeleSingleFinite_snd_of_ne F hne, map_zero]; exact zero_le
        exact hIn (adeleSingleFinite F v u).2 hmem_int hmem_I
      have h1 := eq_one_of_mapsTo_centeredArc_pi_div_two (v.adicCompletionIntegers F).toAddSubgroup
        (PontryaginDual.map (adeleSingleFiniteMul F v) χ) harc hx
      have heq := DFunLike.congr_fun
        ((localFinitePontryaginEquiv v).apply_symm_apply
          (PontryaginDual.map (adeleSingleFiniteMul F v) χ))
        (Multiplicative.ofAdd x)
      rw [mul_comm]
      have hval := congrArg (Subtype.val : Circle → ℂ) (heq.trans h1)
      rw [coe_localFinitePontryaginEquiv_apply, toAdd_ofAdd] at hval
      exact hval
    have hball :=
      (forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v (a_fin_raw v)).mp htriv
    rw [hmult0, Nat.cast_zero, neg_zero, valuationBall_zero, SetLike.mem_coe,
      v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring] at hball
    exact hball
  let a : 𝔸[F] := (a_inf, ⟨a_fin_raw, hfin_ev⟩)
  refine ⟨Multiplicative.ofAdd a, PontryaginDual.ext fun y ↦ ?_⟩
  have hagree_inf (w : InfinitePlace F) (x : w.Completion) :
      globalDualityCharacter F (Multiplicative.ofAdd a)
          (Multiplicative.ofAdd (adeleSingleInfinite F w x)) =
        χ (Multiplicative.ofAdd (adeleSingleInfinite F w x)) := by
    refine Subtype.ext ?_
    rw [coe_globalDualityCharacter_apply, toAdd_ofAdd, toAdd_ofAdd]
    have hprod : a * adeleSingleInfinite F w x = adeleSingleInfinite F w (a_inf w * x) := by
      refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
      · change a.1 w' * (adeleSingleInfinite F w x).1 w' = _
        by_cases hw : w' = w
        · subst hw; simp [a]
        · simp [adeleSingleInfinite_fst_of_ne F hw]
      · change a.2 v' * (adeleSingleInfinite F w x).2 v' = _
        simp
    rw [hprod, globalStdAddChar_adeleSingleInfinite]
    have h := congrArg (Subtype.val : Circle → ℂ) <| DFunLike.congr_fun
      ((localInfinitePontryaginEquiv w).apply_symm_apply
        (PontryaginDual.map (adeleSingleInfiniteMul F w) χ))
      (Multiplicative.ofAdd x)
    rw [coe_localInfinitePontryaginEquiv_apply, toAdd_ofAdd] at h
    exact h
  have hagree_fin (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
      globalDualityCharacter F (Multiplicative.ofAdd a)
          (Multiplicative.ofAdd (adeleSingleFinite F v x)) =
        χ (Multiplicative.ofAdd (adeleSingleFinite F v x)) := by
    refine Subtype.ext ?_
    rw [coe_globalDualityCharacter_apply, toAdd_ofAdd, toAdd_ofAdd]
    have hprod : a * adeleSingleFinite F v x = adeleSingleFinite F v (a_fin_raw v * x) := by
      refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
      · change a.1 w' * (adeleSingleFinite F v x).1 w' = _
        rw [adeleSingleFinite_fst, adeleSingleFinite_fst]; exact mul_zero (a.1 w')
      · change a.2 v' * (adeleSingleFinite F v x).2 v' = _
        by_cases hv : v' = v
        · subst hv
          rw [adeleSingleFinite_snd_same, adeleSingleFinite_snd_same]; rfl
        · simp [adeleSingleFinite_snd_of_ne F hv]
    rw [hprod, globalStdAddChar_adeleSingleFinite]
    have h := congrArg (Subtype.val : Circle → ℂ) <| DFunLike.congr_fun
      ((localFinitePontryaginEquiv v).apply_symm_apply
        (PontryaginDual.map (adeleSingleFiniteMul F v) χ))
      (Multiplicative.ofAdd x)
    rw [coe_localFinitePontryaginEquiv_apply, toAdd_ofAdd] at h
    exact h
  have hfun : (fun z : 𝔸[F] ↦ globalDualityCharacter F (Multiplicative.ofAdd a)
        (Multiplicative.ofAdd z)) =
      (fun z : 𝔸[F] ↦ χ (Multiplicative.ofAdd z)) := by
    refine Continuous.ext_on (adele_dense_finset_sums F)
      ((globalDualityCharacter F (Multiplicative.ofAdd a)).continuous.comp continuous_ofAdd)
      (χ.continuous.comp continuous_ofAdd) ?_
    rintro z ⟨T, hz⟩
    dsimp only
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    rw [ofAdd_add, map_mul, map_mul, ofAdd_sum, ofAdd_sum, map_prod, map_prod, map_prod, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun w _ ↦ hagree_inf w (z.1 w)
    · exact Finset.prod_congr rfl fun v _ ↦ hagree_fin v (z.2 v)
  exact congrFun hfun y.toAdd

/-- **Global adelic Pontryagin self-duality:** topological group isomorphism
$\mathbb{A}_F \simeq \widehat{\mathbb{A}_F}$ induced by `globalDualityCharacter F`. -/
noncomputable def adelePontryaginEquiv :
    Multiplicative 𝔸[F] ≃ₜ* PontryaginDual (Multiplicative 𝔸[F]) :=
  let e : Multiplicative 𝔸[F] ≃* PontryaginDual (Multiplicative 𝔸[F]) :=
    MulEquiv.ofBijective (globalDualityCharacter F)
      ⟨globalDualityCharacter_injective F, globalDualityCharacter_surjective F⟩
  { toMulEquiv := e
    continuous_toFun := continuous_globalDualityCharacter F
    continuous_invFun := continuous_mulEquiv_symm_of_continuousAt_one e <| by
      classical
      let S_ram : Finset (HeightOneSpectrum (𝓞 F)) :=
        (Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one F)).toFinset
      let K_sub : AddSubgroup 𝔸[F] :=
        { carrier := adeleStageFactorEmbed F S_ram ''
            ({(0 : sAdeleRing F S_ram)} ×ˢ Set.univ)
          zero_mem' := ⟨(0, 0), ⟨rfl, trivial⟩, map_zero _⟩
          add_mem' := by
            rintro _ _ ⟨⟨s₁, t₁⟩, ⟨h1, _⟩, rfl⟩ ⟨⟨s₂, t₂⟩, ⟨h2, _⟩, rfl⟩
            change s₁ = 0 at h1
            change s₂ = 0 at h2
            subst h1; subst h2
            refine ⟨(0, t₁ + t₂), ⟨rfl, trivial⟩, ?_⟩
            rw [← map_add]; congr 1; exact Prod.ext (zero_add 0).symm rfl
          neg_mem' := by
            rintro _ ⟨⟨s₁, t⟩, ⟨h1, _⟩, rfl⟩
            change s₁ = 0 at h1
            subst h1
            refine ⟨(0, -t), ⟨rfl, trivial⟩, ?_⟩
            rw [← map_neg]; congr 1; exact Prod.ext neg_zero.symm rfl }
      have hK_comp : IsCompact (K_sub : Set 𝔸[F]) :=
        (isCompact_singleton.prod isCompact_univ).image
          (isOpenEmbedding_adeleStageFactorEmbed F S_ram).continuous
      let W : Set (PontryaginDual (Multiplicative 𝔸[F])) :=
        {χ | Set.MapsTo χ (Multiplicative.ofAdd '' (K_sub : Set 𝔸[F]))
          (Circle.centeredArc (π / 2))}
      have hW_open : IsOpen W := isOpen_mapsTo_centeredArc (hK_comp.image continuous_ofAdd)
      have h1W : (1 : PontryaginDual (Multiplicative 𝔸[F])) ∈ W :=
        fun _ _ ↦ mem_centeredArc_pi_div_two_one
      have hcoord_inf (χ : PontryaginDual (Multiplicative 𝔸[F])) (w : InfinitePlace F) :
          (e.symm χ).toAdd.1 w =
            ((localInfinitePontryaginEquiv w).symm
              (PontryaginDual.map (adeleSingleInfiniteMul F w) χ)).toAdd := by
        have h : localInfinitePontryaginEquiv w (Multiplicative.ofAdd ((e.symm χ).toAdd.1 w)) =
            PontryaginDual.map (adeleSingleInfiniteMul F w) χ := by
          refine PontryaginDual.ext fun x ↦ Subtype.ext ?_
          rw [coe_localInfinitePontryaginEquiv_apply, toAdd_ofAdd]
          have heq := DFunLike.congr_fun (e.apply_symm_apply χ)
            (Multiplicative.ofAdd (adeleSingleInfinite F w x.toAdd))
          have hprod : (e.symm χ).toAdd * adeleSingleInfinite F w x.toAdd =
              adeleSingleInfinite F w ((e.symm χ).toAdd.1 w * x.toAdd) := by
            refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
            · change (e.symm χ).toAdd.1 w' * (adeleSingleInfinite F w x.toAdd).1 w' = _
              by_cases hw : w' = w
              · subst hw; simp
              · simp [adeleSingleInfinite_fst_of_ne F hw]
            · change (e.symm χ).toAdd.2 v' * (adeleSingleInfinite F w x.toAdd).2 v' = _; simp
          have hval := congrArg (Subtype.val : Circle → ℂ) heq
          change globalStdAddChar F ((e.symm χ).toAdd * adeleSingleInfinite F w x.toAdd) = _ at hval
          rwa [hprod, globalStdAddChar_adeleSingleInfinite] at hval
        exact congrArg Multiplicative.toAdd
          (((localInfinitePontryaginEquiv w).symm_apply_apply _).symm.trans
            (congrArg (localInfinitePontryaginEquiv w).symm h))
      have hcoord_fin (χ : PontryaginDual (Multiplicative 𝔸[F])) (v : HeightOneSpectrum (𝓞 F)) :
          (e.symm χ).toAdd.2 v =
            ((localFinitePontryaginEquiv v).symm
              (PontryaginDual.map (adeleSingleFiniteMul F v) χ)).toAdd := by
        have h : localFinitePontryaginEquiv v (Multiplicative.ofAdd ((e.symm χ).toAdd.2 v)) =
            PontryaginDual.map (adeleSingleFiniteMul F v) χ := by
          refine PontryaginDual.ext fun x ↦ Subtype.ext ?_
          rw [coe_localFinitePontryaginEquiv_apply, toAdd_ofAdd]
          have heq := DFunLike.congr_fun (e.apply_symm_apply χ)
            (Multiplicative.ofAdd (adeleSingleFinite F v x.toAdd))
          have hprod : (e.symm χ).toAdd * adeleSingleFinite F v x.toAdd =
              adeleSingleFinite F v ((e.symm χ).toAdd.2 v * x.toAdd) := by
            refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
            · change (e.symm χ).toAdd.1 w' * (adeleSingleFinite F v x.toAdd).1 w' = _
              rw [adeleSingleFinite_fst, adeleSingleFinite_fst]; exact mul_zero _
            · change (e.symm χ).toAdd.2 v' * (adeleSingleFinite F v x.toAdd).2 v' = _
              by_cases hv : v' = v
              · subst hv; simp
              · simp [adeleSingleFinite_snd_of_ne F hv]
          have hval := congrArg (Subtype.val : Circle → ℂ) heq
          change globalStdAddChar F ((e.symm χ).toAdd * adeleSingleFinite F v x.toAdd) = _ at hval
          rwa [hprod, globalStdAddChar_adeleSingleFinite] at hval
        exact congrArg Multiplicative.toAdd
          (((localFinitePontryaginEquiv v).symm_apply_apply _).symm.trans
            (congrArg (localFinitePontryaginEquiv v).symm h))
      have hmem_stage (χ : PontryaginDual (Multiplicative 𝔸[F])) (hχ : χ ∈ W) :
          (e.symm χ).toAdd ∈ adeleStageSubgroup F S_ram := by
        intro v hv
        have hmult0 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
          refine (localDifferentNorm_eq_one_iff v).mp ?_
          by_contra hne
          exact hv ((Filter.eventually_cofinite.mp
            (eventually_localDifferentNorm_eq_one F)).mem_toFinset.mpr hne)
        have htriv : ∀ x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
            localFiniteStdAddChar v (x * (e.symm χ).toAdd.2 v) = 1 := fun x hx ↦ by
          have hxK : adeleSingleFinite F v x ∈ K_sub := by
            let t : ∀ u : {u : HeightOneSpectrum (𝓞 F) // u ∉ S_ram},
                u.1.adicCompletionIntegers F :=
              fun u ↦ if hu : u.1 = v then hu ▸ ⟨x, hx⟩ else 0
            refine ⟨(0, t), ⟨rfl, trivial⟩, Prod.ext ?_ (DFunLike.ext _ _ fun u ↦ ?_)⟩
            · exact adeleStageFactorEmbed_fst F S_ram (0, t)
            · by_cases huS : u ∈ S_ram
              · rw [adeleStageFactorEmbed_snd_of_mem F S_ram (0, t) huS]
                have hne : u ≠ v := fun h ↦ hv (h ▸ huS)
                rw [adeleSingleFinite_snd_of_ne F hne]; rfl
              · rw [adeleStageFactorEmbed_snd_of_notMem F S_ram (0, t) huS]
                by_cases huv : u = v
                · subst huv; simp [t]
                · rw [adeleSingleFinite_snd_of_ne F huv]; simp [t, huv]
          have h1 := eq_one_of_mapsTo_centeredArc_pi_div_two K_sub χ (fun y hy ↦ hχ ⟨y, hy, rfl⟩)
            hxK
          have heq := DFunLike.congr_fun (e.apply_symm_apply χ)
            (Multiplicative.ofAdd (adeleSingleFinite F v x))
          have hprod : (e.symm χ).toAdd * adeleSingleFinite F v x =
              adeleSingleFinite F v ((e.symm χ).toAdd.2 v * x) := by
            refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
            · change (e.symm χ).toAdd.1 w' * (adeleSingleFinite F v x).1 w' = _
              rw [adeleSingleFinite_fst, adeleSingleFinite_fst]; exact mul_zero _
            · change (e.symm χ).toAdd.2 v' * (adeleSingleFinite F v x).2 v' = _
              by_cases hv' : v' = v
              · subst hv'; simp
              · simp [adeleSingleFinite_snd_of_ne F hv']
          have hval := congrArg (Subtype.val : Circle → ℂ) (heq.trans h1)
          change globalStdAddChar F ((e.symm χ).toAdd * adeleSingleFinite F v x) = 1 at hval
          rw [hprod, globalStdAddChar_adeleSingleFinite, mul_comm] at hval
          exact hval
        have hball := (forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v
          ((e.symm χ).toAdd.2 v)).mp htriv
        rw [hmult0, Nat.cast_zero, neg_zero, valuationBall_zero, SetLike.mem_coe,
          v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring] at hball
        exact hball
      let g : W → sAdeleRing F S_ram ×
          (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S_ram}, v.1.adicCompletionIntegers F) :=
        fun χ ↦ (((e.symm χ.1).toAdd.1, fun v : S_ram ↦ (e.symm χ.1).toAdd.2 v.1),
          fun v ↦ ⟨(e.symm χ.1).toAdd.2 v.1, hmem_stage χ.1 χ.2 v.1 v.2⟩)
      have hg_cont : Continuous g := by
        refine ((continuous_pi fun w ↦ ?_).prodMk (continuous_pi fun v ↦ ?_)).prodMk
          (continuous_pi fun v ↦ ?_)
        · exact (continuous_toAdd.comp <| (localInfinitePontryaginEquiv w).symm.continuous.comp <|
            (PontryaginDual.map (adeleSingleInfiniteMul F w)).continuous.comp
              continuous_subtype_val).congr fun χ ↦ (hcoord_inf χ.1 w).symm
        · exact (continuous_toAdd.comp <| (localFinitePontryaginEquiv v.1).symm.continuous.comp <|
            (PontryaginDual.map (adeleSingleFiniteMul F v.1)).continuous.comp
              continuous_subtype_val).congr fun χ ↦ (hcoord_fin χ.1 v.1).symm
        · refine Continuous.subtype_mk ?_ _
          exact (continuous_toAdd.comp <| (localFinitePontryaginEquiv v.1).symm.continuous.comp <|
            (PontryaginDual.map (adeleSingleFiniteMul F v.1)).continuous.comp
              continuous_subtype_val).congr fun χ ↦ (hcoord_fin χ.1 v.1).symm
      have hfactor : ∀ χ : W,
          e.symm χ.1 = Multiplicative.ofAdd (adeleStageFactorEmbed F S_ram (g χ)) := fun χ ↦ by
        refine Multiplicative.toAdd.injective (Prod.ext ?_ (DFunLike.ext _ _ fun v ↦ ?_))
        · exact (adeleStageFactorEmbed_fst F S_ram (g χ)).symm
        · by_cases hv : v ∈ S_ram
          · exact (adeleStageFactorEmbed_snd_of_mem F S_ram (g χ) hv).symm
          · exact (adeleStageFactorEmbed_snd_of_notMem F S_ram (g χ) hv).symm
      have hcont_on : ContinuousOn e.symm W := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_ofAdd.comp
          ((isOpenEmbedding_adeleStageFactorEmbed F S_ram).continuous.comp hg_cont)).congr
          fun χ ↦ (hfactor χ).symm
      exact hcont_on.continuousAt (hW_open.mem_nhds h1W) }

/-- Underlying homomorphism formula for `adelePontryaginEquiv F`. -/
theorem adelePontryaginEquiv_toFun (a : Multiplicative 𝔸[F]) :
    adelePontryaginEquiv F a = globalDualityCharacter F a := by
  rfl

@[simp] theorem coe_adelePontryaginEquiv_apply (a y : Multiplicative 𝔸[F]) :
    (adelePontryaginEquiv F a y : ℂ) = globalStdAddChar F (a.toAdd * y.toAdd) := by
  rfl

/-- The global Pontryagin duality homomorphism `globalDualityCharacter F` is bijective. -/
theorem globalDualityCharacter_bijective : Function.Bijective (globalDualityCharacter F) :=
  (adelePontryaginEquiv F).bijective

end GlobalPontryaginDuality

end

end NumberField.AdelicTamagawa
