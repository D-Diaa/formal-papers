module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Support

/-!
# S-Local Rational Adeles, S-Ideles, and Schwartz--Bruhat Functions

For a finite set $S_f$ of finite places of $\mathbb{Q}$ (representing the finite places in
$S = \{\infty\} \cup S_f$, so $|S| = |S_f| + 1$), this module defines the canonical $S$-local
adelic objects over $\mathbb{Q}$ directly on Mathlib's and TauCeti's genuine global completions:

* `NumberField.AdelicTheta.RatSAdele S_f`: the $S$-local rational adele ring
  $\mathbb{A}_{\mathbb{Q}, S} = \mathbb{Q}_\infty \times \prod_{v \in S_f} \mathbb{Q}_v$, built
  from `Rat.infinitePlace.Completion` and `v.adicCompletion ℚ`.
* `NumberField.AdelicTheta.RatSIdele S_f`: the $S$-local idele group
  $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) = (\mathbb{A}_{\mathbb{Q}, S})^\times$.
* `NumberField.AdelicTheta.ratSIdeleNorm S_f`: the $S$-local idelic norm
  $\lvert \cdot \rvert_{\mathbb{Q}, S} : \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) \to
  \mathbb{R}_{>0}^\times$, given by $\lvert g_\infty \rvert_\infty \cdot \prod_{v \in S_f}
  \|g_v\|_v$, agreeing with `TauCeti.GlobalNumberFields.ideleNorm` under the canonical inclusion of
  $S$-local ideles into `NumberField.IdeleGroup (𝓞 ℚ) ℚ`.
* `NumberField.AdelicTheta.ratSIdeleClassNormOne S_f`: the norm-one $S$-local idele class group
  $J_{\mathbb{Q}, S}^1 = \ker(\lvert \cdot \rvert_{\mathbb{Q}, S}) \le
  \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) / \mathcal{O}_{\mathbb{Q}, S}^\times$, shown to be a
  compact second-countable Hausdorff topological group with canonical normalized Haar probability
  measure `NumberField.AdelicTheta.ratSIdeleClassNormOneHaar S_f`, so that every continuous
  character $\omega : J_{\mathbb{Q}, S}^1 \to \mathbb{C}^\times$ is unitary.
* `NumberField.AdelicTheta.RatSSchwartz S_f`: the Schwartz--Bruhat space
  $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ of finite linear combinations of elementary tensors
  $f_\infty \otimes f_f$, where $f_\infty \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ (via
  `NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace`) and
  $f_f \in C_c^\infty(\prod_{v \in S_f} \mathbb{Q}_v, \mathbb{C})$ (`TauCeti.localSchwartz`).

## Main declarations

* `NumberField.AdelicTheta.RatSAdele`, `NumberField.AdelicTheta.RatSIdele`: the $S$-local adele
  ring and idele group of $\mathbb{Q}$.
* `NumberField.AdelicTheta.ratSIdeleNorm`, `NumberField.AdelicTheta.ideleNorm_ratSIdeleToIdele`:
  the $S$-local idelic norm and compatibility with `TauCeti.GlobalNumberFields.ideleNorm`.
* `NumberField.AdelicTheta.ratSUnitEmbed`, `NumberField.AdelicTheta.exists_sUnit_mul_canonical`:
  the diagonal embedding of the rational $S$-units into $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$,
  the product formula, and the fundamental domain representative of any $S$-local idele.
* `NumberField.AdelicTheta.isClosed_range_ratSUnitEmbed`,
  `NumberField.AdelicTheta.isCompact_ratSIdeleClassNormOne`,
  `NumberField.AdelicTheta.norm_apply_eq_one_of_ratSIdeleClassNormOneChar`,
  `NumberField.AdelicTheta.ratSIdeleClassNormOneHaar`: discreteness of $\mathcal{O}_{\mathbb{Q},
  S}^\times$, compactness and Haar probability measure of $J_{\mathbb{Q}, S}^1$, and unitarity of
  its continuous characters.
* `NumberField.AdelicTheta.RatSSchwartz`, `NumberField.AdelicTheta.RatSSchwartz.exists_domination`:
  the complex vector space $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ with its rapid archimedean
  decay and nonarchimedean compact-support domination properties.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace Rat.HeightOneSpectrum TauCeti.GlobalNumberFields
open scoped NNReal NumberField SchwartzMap

namespace NumberField.AdelicTheta

section RatSAdeleAndSIdele

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- The finite $S$-local factor $\prod_{v \in S_f} \mathbb{Q}_v$ of the $S$-local adeles. -/
abbrev RatSFiniteAdele := (v : S_f) → v.1.adicCompletion ℚ

/-- The $S$-local rational adele ring
$\mathbb{A}_{\mathbb{Q}, S} = \mathbb{Q}_\infty \times \prod_{v \in S_f} \mathbb{Q}_v$, where
$S = \{\infty\} \cup S_f$. -/
abbrev RatSAdele := Rat.infinitePlace.Completion × RatSFiniteAdele S_f

/-- The $S$-local rational idele group
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) = (\mathbb{A}_{\mathbb{Q}, S})^\times$. -/
abbrev RatSIdele := (RatSAdele S_f)ˣ

/-- The canonical real isomorphism $\mathbb{Q}_\infty \simeq_{+,\times} \mathbb{R}$. -/
noncomputable abbrev ratRealEquiv : Rat.infinitePlace.Completion ≃+* ℝ :=
  Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace

/-- The canonical isometry $\mathbb{Q}_\infty \simeq_i \mathbb{R}$. -/
noncomputable abbrev ratRealIsometry : Rat.infinitePlace.Completion ≃ᵢ ℝ :=
  Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace

@[simp]
theorem ratRealIsometry_apply (x : Rat.infinitePlace.Completion) :
    ratRealIsometry x = ratRealEquiv x := rfl

theorem norm_ratRealEquiv (x : Rat.infinitePlace.Completion) :
    |ratRealEquiv x| = ‖x‖ := by
  have h := ratRealIsometry.dist_eq x 0
  rw [ratRealIsometry_apply, ratRealIsometry_apply, map_zero, dist_zero_right, dist_zero_right,
    Real.norm_eq_abs] at h
  exact h

/-- Diagonal embedding of $\mathbb{Q}$ into the $S$-local adeles $\mathbb{A}_{\mathbb{Q}, S}$. -/
noncomputable def ratSAdeleDiag : ℚ →+* RatSAdele S_f :=
  RingHom.prod (algebraMap ℚ Rat.infinitePlace.Completion)
    (RingHom.pi fun v : S_f ↦ algebraMap ℚ (v.1.adicCompletion ℚ))

@[simp]
theorem ratSAdeleDiag_fst (q : ℚ) :
    (ratSAdeleDiag S_f q).1 = algebraMap ℚ Rat.infinitePlace.Completion q := rfl

@[simp]
theorem ratSAdeleDiag_snd (q : ℚ) (v : S_f) :
    (ratSAdeleDiag S_f q).2 v = algebraMap ℚ (v.1.adicCompletion ℚ) q := rfl

theorem ratRealEquiv_algebraMap (q : ℚ) :
    ratRealEquiv (algebraMap ℚ Rat.infinitePlace.Completion q) = (q : ℝ) := by
  have h : ratRealEquiv.toRingHom.comp (algebraMap ℚ Rat.infinitePlace.Completion) =
      algebraMap ℚ ℝ := Subsingleton.elim _ _
  exact congrArg (fun f : ℚ →+* ℝ ↦ f q) h

/-- The real coordinate of a diagonal rational element is the rational cast to $\mathbb{R}$. -/
theorem ratRealEquiv_ratSAdeleDiag_fst (q : ℚ) :
    ratRealEquiv (ratSAdeleDiag S_f q).1 = (q : ℝ) := by
  rw [ratSAdeleDiag_fst, ratRealEquiv_algebraMap]

/-- Diagonal embedding of $\mathbb{Q}^\times$ into $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$. -/
noncomputable def ratSIdeleDiag : ℚˣ →* RatSIdele S_f :=
  Units.map (ratSAdeleDiag S_f).toMonoidHom

@[simp]
theorem coe_ratSIdeleDiag (q : ℚˣ) :
    ((ratSIdeleDiag S_f q : RatSIdele S_f) : RatSAdele S_f) = ratSAdeleDiag S_f (q : ℚ) := rfl

/-- The diagonal embedding of the rational $S$-units $\mathcal{O}_{\mathbb{Q}, S}^\times$ into
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$. -/
noncomputable def ratSUnitEmbed :
    ((S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) →* RatSIdele S_f :=
  (ratSIdeleDiag S_f).comp (Subgroup.subtype _)

@[simp]
theorem coe_ratSUnitEmbed (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    ((ratSUnitEmbed S_f u : RatSIdele S_f) : RatSAdele S_f) = ratSAdeleDiag S_f ((u : ℚˣ) : ℚ) :=
  rfl

/-- Auxiliary real-valued $S$-local idelic norm:
$\lvert g \rvert_{\mathbb{Q}, S} = \|g_\infty\|_\infty \cdot \prod_{v \in S_f} \|g_v\|_v$. -/
noncomputable def ratSIdeleNormReal (g : RatSIdele S_f) : ℝ :=
  ‖(g : RatSAdele S_f).1‖ * ∏ v : S_f, ‖(g : RatSAdele S_f).2 v‖

theorem ratSIdeleNormReal_def (g : RatSIdele S_f) :
    ratSIdeleNormReal S_f g = ‖(g : RatSAdele S_f).1‖ * ∏ v : S_f, ‖(g : RatSAdele S_f).2 v‖ :=
  rfl

theorem ratSIdeleNormReal_pos (g : RatSIdele S_f) : 0 < ratSIdeleNormReal S_f g := by
  have h1 : (g : RatSAdele S_f).1 ≠ 0 := by
    intro h0
    have hmul := congrArg Prod.fst g.mul_inv
    simp only [Prod.fst_mul, Prod.fst_one, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have h2 : ∀ v : S_f, (g : RatSAdele S_f).2 v ≠ 0 := by
    intro v h0
    have hmul := congrArg (fun x : RatSAdele S_f ↦ x.2 v) g.mul_inv
    simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_pos (norm_pos_iff.mpr h1) (Finset.prod_pos fun v _ ↦ norm_pos_iff.mpr (h2 v))

theorem ratSIdeleNormReal_mul (g h : RatSIdele S_f) :
    ratSIdeleNormReal S_f (g * h) = ratSIdeleNormReal S_f g * ratSIdeleNormReal S_f h := by
  simp only [ratSIdeleNormReal, Units.val_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, norm_mul,
    Finset.prod_mul_distrib]
  ring

theorem ratSIdeleNormReal_one : ratSIdeleNormReal S_f 1 = 1 := by
  simp [ratSIdeleNormReal]

/-- The archimedean coordinate of any $S$-local idele has strictly positive norm. -/
theorem norm_ratSAdele_fst_pos (g : RatSIdele S_f) : 0 < ‖(g : RatSAdele S_f).1‖ := by
  have h1 : (g : RatSAdele S_f).1 ≠ 0 := by
    intro h0
    have hmul := congrArg Prod.fst g.mul_inv
    simp only [Prod.fst_mul, Prod.fst_one, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact norm_pos_iff.mpr h1

/-- If an $S$-local idele has norm $1$ at every finite place in $S_f$, then its $S$-local idelic
norm equals the archimedean norm `‖g_∞‖`. -/
theorem ratSIdeleNormReal_eq_norm_fst_of_fin_eq_one {g : RatSIdele S_f}
    (hg : ∀ v : S_f, ‖(g : RatSAdele S_f).2 v‖ = 1) :
    ratSIdeleNormReal S_f g = ‖(g : RatSAdele S_f).1‖ := by
  rw [ratSIdeleNormReal_def]
  simp [hg]

/-- The $S$-local idelic norm $\lvert \cdot \rvert_{\mathbb{Q}, S} :
\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S}) \to \mathbb{R}_{>0}^\times$. -/
noncomputable def ratSIdeleNorm : RatSIdele S_f →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ (ratSIdeleNormReal S_f g).toNNReal
      map_one' := by simp [ratSIdeleNormReal_one]
      map_mul' := fun g h ↦ by
        rw [ratSIdeleNormReal_mul, Real.toNNReal_mul (ratSIdeleNormReal_pos S_f g).le] }

@[simp]
theorem coe_ratSIdeleNorm (g : RatSIdele S_f) :
    ((ratSIdeleNorm S_f g : ℝ≥0) : ℝ) = ratSIdeleNormReal S_f g :=
  Real.coe_toNNReal _ (ratSIdeleNormReal_pos S_f g).le

/-- Continuity of the real-valued $S$-local idelic norm. -/
@[continuity, fun_prop]
theorem continuous_ratSIdeleNormReal : Continuous (ratSIdeleNormReal S_f) := by
  unfold ratSIdeleNormReal
  refine (continuous_norm.comp (continuous_fst.comp Units.continuous_val)).mul ?_
  classical
  have hprod : ∀ s : Finset S_f,
      Continuous fun g : RatSIdele S_f ↦ ∏ v ∈ s, ‖(g : RatSAdele S_f).2 v‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (continuous_norm.comp
        ((continuous_apply a).comp (continuous_snd.comp Units.continuous_val))).mul ih
  exact hprod Finset.univ

/-- Continuity of the $S$-local idelic norm homomorphism. -/
@[continuity, fun_prop]
theorem continuous_ratSIdeleNorm : Continuous (ratSIdeleNorm S_f) := by
  have h : Continuous fun g : RatSIdele S_f ↦ (ratSIdeleNorm S_f g : ℝ≥0) :=
    continuous_real_toNNReal.comp (continuous_ratSIdeleNormReal S_f)
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ by simp⟩

/-- The canonical `ℚ`-algebra map into `v.adicCompletion ℚ` agrees with `FinitePlace.embedding`. -/
private lemma algebraMap_rat_adicCompletion_eq_embedding (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    algebraMap ℚ (v.adicCompletion ℚ) q = FinitePlace.embedding v q := by
  have h : algebraMap ℚ (v.adicCompletion ℚ) = FinitePlace.embedding v :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ℚ →+* v.adicCompletion ℚ ↦ f q) h

/-- **Product formula for rational $S$-units**: every $u \in \mathcal{O}_{\mathbb{Q}, S}^\times$
has $S$-local idelic norm $1$. -/
@[simp]
theorem ratSIdeleNormReal_ratSUnitEmbed (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    ratSIdeleNormReal S_f (ratSUnitEmbed S_f u) = 1 := by
  have hq : ((u : ℚˣ) : ℚ) ≠ 0 := (u : ℚˣ).ne_zero
  have hfin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S_f →
      normalizedAbsValue (Sum.inl v) ((u : ℚˣ) : ℚ) = 1 := by
    intro v hv
    rw [normalizedAbsValue_inl, HeightOneSpectrum.adicAbv_def,
      Set.unit_valuation_eq_one (S_f : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ u hv]
    simp
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      normalizedAbsValue (Sum.inl v) ((u : ℚˣ) : ℚ)) ⊆ S_f := by
    intro v hv
    by_contra hvS
    exact hv (hfin v hvS)
  have hfinprod : ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), normalizedAbsValue (Sum.inl v) ((u : ℚˣ) : ℚ) =
      ∏ v ∈ S_f, normalizedAbsValue (Sum.inl v) ((u : ℚˣ) : ℚ) :=
    finprod_eq_prod_of_mulSupport_subset _ hsupp
  have hinl := finprod_normalizedAbsValue_inl (K := ℚ) hq
  rw [hfinprod] at hinl
  have hnorm_rat : |(Algebra.norm ℚ) ((u : ℚˣ) : ℚ)| = |((u : ℚˣ) : ℚ)| := by
    rw [Algebra.norm_self]
    rfl
  have hinf_val : ‖(ratSUnitEmbed S_f u : RatSAdele S_f).1‖ = |(((u : ℚˣ) : ℚ) : ℝ)| := by
    rw [← norm_ratRealEquiv, coe_ratSUnitEmbed, ratRealEquiv_ratSAdeleDiag_fst]
  have hfin_eq : (∏ v ∈ S_f, normalizedAbsValue (Sum.inl v) ((u : ℚˣ) : ℚ)) =
      ∏ v : S_f, ‖(ratSUnitEmbed S_f u : RatSAdele S_f).2 v‖ := by
    rw [← Finset.prod_coe_sort S_f]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding, coe_ratSUnitEmbed, ratSAdeleDiag_snd,
      algebraMap_rat_adicCompletion_eq_embedding]
  rw [ratSIdeleNormReal, ← hfin_eq, hinl, hnorm_rat, hinf_val]
  have hqR : ((((u : ℚˣ) : ℚ) : ℝ)) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have habs_cast : ((|((u : ℚˣ) : ℚ)| : ℚ) : ℝ) = |(((u : ℚˣ) : ℚ) : ℝ)| := by
    exact Rat.cast_abs _
  rw [Rat.cast_inv, habs_cast, mul_inv_cancel₀ (abs_ne_zero.mpr hqR)]

@[simp]
theorem ratSIdeleNorm_ratSUnitEmbed (u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    ratSIdeleNorm S_f (ratSUnitEmbed S_f u) = 1 :=
  Units.ext <| NNReal.eq <| by
    rw [coe_ratSIdeleNorm, ratSIdeleNormReal_ratSUnitEmbed, Units.val_one, NNReal.coe_one]

/-- Canonical embedding of an $S$-local idele into the full rational idele group
`NumberField.IdeleGroup (𝓞 ℚ) ℚ` (putting `1` at every finite place outside $S_f$). -/
noncomputable def ratSIdeleToIdele : RatSIdele S_f →* IdeleGroup (𝓞 ℚ) ℚ :=
  { toFun := fun g ↦
      IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace
        (Units.map (MonoidHom.fst _ _) g) *
      ∏ v : S_f, IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v.1
        (Units.map ((Pi.evalMonoidHom _ v).comp (MonoidHom.snd _ _)) g)
    map_one' := by simp
    map_mul' := fun g h ↦ by
      simp only [map_mul, Finset.prod_mul_distrib]
      ac_rfl }

/-- Compatibility of `ratSIdeleNorm` with TauCeti's global `ideleNorm`: the $S$-local norm of
$g \in \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ equals `ideleNorm (ratSIdeleToIdele S_f g)`. -/
theorem ideleNorm_ratSIdeleToIdele (g : RatSIdele S_f) :
    ideleNorm (ratSIdeleToIdele S_f g) = ratSIdeleNorm S_f g := by
  refine Units.ext <| NNReal.eq ?_
  have hdef : ratSIdeleToIdele S_f g =
      IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace
        (Units.map (MonoidHom.fst _ _) g) *
      ∏ v : S_f, IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v.1
        (Units.map ((Pi.evalMonoidHom _ v).comp (MonoidHom.snd _ _)) g) := rfl
  rw [coe_ratSIdeleNorm, ratSIdeleNormReal, hdef, map_mul, Units.val_mul, NNReal.coe_mul,
    coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_apply,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one, map_prod]
  congr 1
  change (((Units.coeHom ℝ≥0) (∏ x : S_f, _)) : ℝ) = _
  rw [map_prod, NNReal.coe_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Units.coeHom_apply, coe_ideleNorm_ofAdicCompletion]
  rfl

/-- The norm-one $S$-local idele subgroup $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})^1$. -/
noncomputable def ratSIdeleNormOne : Subgroup (RatSIdele S_f) :=
  (ratSIdeleNorm S_f).ker

/-- The $S$-local idele class group $J_{\mathbb{Q}, S} = \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})
/ \mathcal{O}_{\mathbb{Q}, S}^\times$. -/
abbrev RatSIdeleClassGroup := RatSIdele S_f ⧸ (ratSUnitEmbed S_f).range

/-- The $S$-local idelic norm descends to the $S$-local idele class group $J_{\mathbb{Q}, S}$. -/
noncomputable def ratSIdeleClassNorm : RatSIdeleClassGroup S_f →* ℝ≥0ˣ :=
  QuotientGroup.lift _ (ratSIdeleNorm S_f) <| by
    rintro _ ⟨u, rfl⟩
    exact ratSIdeleNorm_ratSUnitEmbed S_f u

@[simp]
theorem ratSIdeleClassNorm_mk (g : RatSIdele S_f) :
    ratSIdeleClassNorm S_f (g : RatSIdeleClassGroup S_f) = ratSIdeleNorm S_f g :=
  QuotientGroup.lift_mk _ _ g

/-- The norm-one $S$-local idele class group $J_{\mathbb{Q}, S}^1 = \ker(\lvert\cdot\rvert_S)$. -/
noncomputable def ratSIdeleClassNormOne : Subgroup (RatSIdeleClassGroup S_f) :=
  (ratSIdeleClassNorm S_f).ker

/-- The continuous section $t \mapsto (t, 1, \dots, 1)$ of the $S$-local idelic norm. -/
noncomputable def ratSIdeleNormSection : ℝ≥0ˣ →ₜ* RatSIdele S_f where
  toMonoidHom :=
    (Units.map (MonoidHom.inl Rat.infinitePlace.Completion (RatSFiniteAdele S_f))).comp
      (completionNormSection Rat.infinitePlace).toMonoidHom
  continuous_toFun :=
    (continuous_id.prodMk continuous_const).units_map _ |>.comp
      (completionNormSection Rat.infinitePlace).continuous

@[simp]
theorem ratSIdeleNorm_section (t : ℝ≥0ˣ) :
    ratSIdeleNorm S_f (ratSIdeleNormSection S_f t) = t := by
  refine Units.ext <| NNReal.eq ?_
  rw [coe_ratSIdeleNorm, ratSIdeleNormReal]
  have h1 : ‖(ratSIdeleNormSection S_f t : RatSAdele S_f).1‖ = (t : ℝ) := by
    have := completionNormalizedAbsValue_completionNormSection Rat.infinitePlace t
    rw [completionNormalizedAbsValue_apply, Rat.isReal_infinitePlace.mult_eq_one, pow_one] at this
    exact this
  have h2 : ∀ v : S_f, ‖(ratSIdeleNormSection S_f t : RatSAdele S_f).2 v‖ = 1 := fun v ↦ by
    change ‖(1 : v.1.adicCompletion ℚ)‖ = 1
    exact norm_one
  simp [h1, h2]

/-- The norm-one component of an $S$-local idele $g$ under the archimedean section:
$g_1 = g \cdot \tau(\lvert g \rvert_{\mathbb{Q}, S})^{-1}$. -/
noncomputable def ratSIdeleNormOnePart (g : RatSIdele S_f) : RatSIdele S_f :=
  g * (ratSIdeleNormSection S_f (ratSIdeleNorm S_f g))⁻¹

@[simp]
theorem ratSIdeleNorm_normOnePart (g : RatSIdele S_f) :
    ratSIdeleNorm S_f (ratSIdeleNormOnePart S_f g) = 1 := by
  rw [ratSIdeleNormOnePart, map_mul, map_inv, ratSIdeleNorm_section, mul_inv_cancel]

/-- The class of `ratSIdeleNormOnePart S_f g` lies in $J_{\mathbb{Q}, S}^1$. -/
noncomputable def ratSIdeleClassNormOnePart (g : RatSIdele S_f) : ratSIdeleClassNormOne S_f :=
  ⟨(ratSIdeleNormOnePart S_f g : RatSIdeleClassGroup S_f), by
    change ratSIdeleClassNorm S_f _ = 1
    rw [ratSIdeleClassNorm_mk, ratSIdeleNorm_normOnePart]⟩

/-- Continuous characters of $J_{\mathbb{Q}, S}^1$ valued in $\mathbb{C}^\times$ (in fact unitary
since $J_{\mathbb{Q}, S}^1$ is compact, as proved in `isCompact_ratSIdeleClassNormOne`). -/
abbrev RatSIdeleClassNormOneChar :=
  ContinuousMonoidHom (ratSIdeleClassNormOne S_f) ℂˣ

end RatSAdeleAndSIdele

section CompactnessAndBounds

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- Every compact subset of the finite $S$-local adeles $\prod_{v \in S_f} \mathbb{Q}_v$ is
contained in a product of closed valuation balls `‖x v‖ ≤ (natGenerator v) ^ r v`. -/
theorem exists_norm_le_natGenerator_pow_of_isCompact {K : Set (RatSFiniteAdele S_f)}
    (hK : IsCompact K) :
    ∃ r : S_f → ℕ, ∀ x ∈ K, ∀ v : S_f,
      ‖x v‖ ≤ ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) := by
  have hcoord : ∀ v : S_f, ∃ n : ℕ, ∀ x ∈ K, ‖x v‖ ≤ ((natGenerator v.1 : ℕ) : ℝ) ^ n := by
    intro v
    have hKc : IsCompact ((fun x : RatSFiniteAdele S_f ↦ ‖x v‖) '' K) :=
      hK.image (continuous_norm.comp (continuous_apply v))
    obtain ⟨B, hB⟩ := hKc.bddAbove
    have hp : (1 : ℝ) < (natGenerator v.1 : ℕ) := by
      exact_mod_cast (prime_natGenerator v.1).one_lt
    obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt hp).eventually (Filter.eventually_gt_atTop B) |>.exists
    refine ⟨n, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans hn.le⟩
  choose r hr using hcoord
  exact ⟨r, fun x hx v ↦ hr v x hx⟩

/-- For a finite place $v$ of $\mathbb{Q}$, the $v$-adic norm of the rational prime $p_v$ is
$p_v^{-1}$. -/
theorem norm_algebraMap_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    ‖algebraMap ℚ (v.adicCompletion ℚ) (natGenerator v : ℚ)‖ = ((natGenerator v : ℕ) : ℝ)⁻¹ := by
  rw [algebraMap_rat_adicCompletion_eq_embedding, ← FinitePlace.mk_apply]
  exact finitePlace_mk_natGenerator v

/-- For distinct finite places $v \ne w$ of $\mathbb{Q}$, the $w$-adic norm of the rational prime
$p_v$ is $1$. -/
theorem norm_algebraMap_natGenerator_of_ne {v w : HeightOneSpectrum (𝓞 ℚ)} (h : w ≠ v) :
    ‖algebraMap ℚ (w.adicCompletion ℚ) (natGenerator v : ℚ)‖ = 1 := by
  rw [algebraMap_rat_adicCompletion_eq_embedding, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def, valuation_natGenerator_of_ne h]
  simp

/-- The $v$-adic norm of a nonzero element of $\mathbb{Q}_v$ is an integer power of $p_v$. -/
theorem norm_adicCompletion_rat_eq_natGenerator_zpow (v : HeightOneSpectrum (𝓞 ℚ))
    {x : v.adicCompletion ℚ} (hx : x ≠ 0) :
    ‖x‖ = ((natGenerator v : ℕ) : ℝ) ^ WithZero.log (Valued.v x) := by
  rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx, absNorm_asIdeal]

/-- In $\mathbb{Q}_v$, multiplying an arbitrary unit $u \in \mathbb{Q}_v^\times$ by $p_v^k$
(with $k = \mathrm{log}(\mathrm{Valued.v}\, u)$) produces a unit of norm $1$. -/
theorem exists_zpow_natGenerator_mul_norm_eq_one (v : HeightOneSpectrum (𝓞 ℚ))
    (u : (v.adicCompletion ℚ)ˣ) :
    ∃ k : ℤ, ‖algebraMap ℚ (v.adicCompletion ℚ) ((natGenerator v : ℚ) ^ k) *
      (u : v.adicCompletion ℚ)‖ = 1 := by
  refine ⟨WithZero.log (Valued.v (u : v.adicCompletion ℚ)), ?_⟩
  have hp_pos : (0 : ℝ) < (natGenerator v : ℕ) := by
    exact_mod_cast (prime_natGenerator v).pos
  rw [norm_mul, map_zpow₀, norm_zpow, norm_algebraMap_natGenerator,
    norm_adicCompletion_rat_eq_natGenerator_zpow v u.ne_zero, inv_zpow,
    ← zpow_neg, ← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]

/-- **Fundamental domain of $\mathcal{O}_{\mathbb{Q}, S}^\times$ in
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$**: every $S$-local idele $g$ can be multiplied by a
rational $S$-unit $u \in \mathcal{O}_{\mathbb{Q}, S}^\times$ so that $u g$ has positive real
coordinate equal to $\lvert g \rvert_{\mathbb{Q}, S}$ and $v$-adic norm $1$ at every $v \in S_f$. -/
theorem exists_sUnit_mul_canonical (g : RatSIdele S_f) :
    ∃ u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      ratRealEquiv ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f).1 =
        ratSIdeleNormReal S_f g ∧
      ∀ v : S_f, ‖((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f).2 v‖ = 1 := by
  classical
  -- At each `v ∈ S_f`, choose `k v : ℤ` so `p_v ^ (k v) * g_v` has norm `1`.
  have hg_ne : ∀ v : S_f, (g : RatSAdele S_f).2 v ≠ 0 := by
    intro v h0
    have hmul := congrArg (fun x : RatSAdele S_f ↦ x.2 v) g.mul_inv
    simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hchoose : ∀ v : S_f,
      ∃ k : ℤ, ‖algebraMap ℚ (v.1.adicCompletion ℚ) ((natGenerator v.1 : ℚ) ^ k) *
        (g : RatSAdele S_f).2 v‖ = 1 := fun v ↦
    exists_zpow_natGenerator_mul_norm_eq_one v.1 (Units.mk0 _ (hg_ne v))
  choose k hk using hchoose
  -- Form the positive $S$-unit `u₀ = ∏ v : S_f, primeUnit S_f v ^ (k v)`.
  let u₀ : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
    ∏ v : S_f, TauCeti.NumberField.SUnit.primeUnit S_f v ^ (k v)
  have hu₀_val : ((u₀ : ℚˣ) : ℚ) = ∏ v : S_f, (natGenerator v.1 : ℚ) ^ (k v) := by
    have h1 : (u₀ : ℚˣ) = ∏ v : S_f, (TauCeti.NumberField.SUnit.primeUnit S_f v : ℚˣ) ^ (k v) := by
      simp [u₀]
    rw [h1]
    change (Units.coeHom ℚ) (∏ v : S_f, (TauCeti.NumberField.SUnit.primeUnit S_f v : ℚˣ) ^ (k v)) =
      _
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [TauCeti.NumberField.SUnit.coe_primeUnit]
  -- Pick sign `ε ∈ {1, -1}` so that `ε * (u₀ * g)_∞ > 0`.
  let x₀ : ℝ := ratRealEquiv ((ratSUnitEmbed S_f u₀ * g : RatSIdele S_f) : RatSAdele S_f).1
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm := ratSIdeleNormReal_pos S_f (ratSUnitEmbed S_f u₀ * g)
    rw [ratSIdeleNormReal, ← norm_ratRealEquiv] at hnorm
    change 0 < |x₀| * ∏ v : S_f, ‖((ratSUnitEmbed S_f u₀ * g : RatSIdele S_f) : RatSAdele S_f).2 v‖
      at hnorm
    rw [h0, abs_zero, zero_mul] at hnorm
    exact lt_irrefl 0 hnorm
  let negOneUnit : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
    ⟨-1, fun v _ ↦ by simp⟩
  let ε : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := if 0 < x₀ then 1 else negOneUnit
  have hε_val : ((ε : ℚˣ) : ℚ) = if 0 < x₀ then 1 else -1 := by
    dsimp only [ε]
    split_ifs <;> rfl
  let u : (S_f : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := ε * u₀
  have hfin_norm : ∀ v : S_f,
      ‖((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f).2 v‖ = 1 := by
    intro v
    have hε_norm : ‖algebraMap ℚ (v.1.adicCompletion ℚ) ((ε : ℚˣ) : ℚ)‖ = 1 := by
      rw [hε_val]
      split_ifs <;> simp
    have hu₀_norm :
        ‖algebraMap ℚ (v.1.adicCompletion ℚ) ((u₀ : ℚˣ) : ℚ) * (g : RatSAdele S_f).2 v‖ = 1 := by
      rw [norm_mul, hu₀_val, map_prod, norm_prod, Finset.prod_eq_single v]
      · rw [← norm_mul]
        exact hk v
      · intro w _ hwv
        have hne : v.1 ≠ w.1 := fun heq ↦ hwv (Subtype.ext heq.symm)
        rw [map_zpow₀, norm_zpow, norm_algebraMap_natGenerator_of_ne hne, one_zpow]
      · intro hv
        exact absurd (Finset.mem_univ v) hv
    simp only [u, map_mul, Units.val_mul, Prod.snd_mul, Pi.mul_apply, coe_ratSUnitEmbed,
      ratSAdeleDiag_snd, mul_assoc, norm_mul, hε_norm, one_mul]
    rw [← norm_mul]
    exact hu₀_norm
  refine ⟨u, ?_, hfin_norm⟩
  have hpos : 0 < ratRealEquiv ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f).1 := by
    have hmul : ratRealEquiv ((ratSUnitEmbed S_f u * g : RatSIdele S_f) : RatSAdele S_f).1 =
        (((ε : ℚˣ) : ℚ) : ℝ) * x₀ := by
      simp only [u, x₀, map_mul, Units.val_mul, Prod.fst_mul, coe_ratSUnitEmbed, ratSAdeleDiag_fst,
        ratRealEquiv_algebraMap, mul_assoc]
    rw [hmul, hε_val]
    split_ifs with h
    · simpa using h
    · have hx₀_neg : x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hx₀_ne
      simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Left.neg_pos_iff]
      exact hx₀_neg
  have hnorm_eq : ratSIdeleNormReal S_f (ratSUnitEmbed S_f u * g) = ratSIdeleNormReal S_f g := by
    rw [ratSIdeleNormReal_mul, ratSIdeleNormReal_ratSUnitEmbed, one_mul]
  rw [← hnorm_eq, ratSIdeleNormReal]
  simp only [hfin_norm, Finset.prod_const_one, mul_one, ← norm_ratRealEquiv, abs_of_pos hpos]

/-- The diagonal embedding of the rational $S$-units into $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q},
S})$ is injective. -/
theorem ratSUnitEmbed_injective : Function.Injective (ratSUnitEmbed S_f) := by
  intro u₁ u₂ h
  have hfst : ratRealEquiv ((ratSUnitEmbed S_f u₁ : RatSIdele S_f) : RatSAdele S_f).1 =
      ratRealEquiv ((ratSUnitEmbed S_f u₂ : RatSIdele S_f) : RatSAdele S_f).1 :=
    congrArg (fun g : RatSIdele S_f ↦ ratRealEquiv (g : RatSAdele S_f).1) h
  simp only [coe_ratSUnitEmbed, ratRealEquiv_ratSAdeleDiag_fst, Rat.cast_inj] at hfst
  exact Subtype.ext (Units.ext hfst)

/-- For every finite place $v$ of $\mathbb{Q}$, the unit sphere $\{x \in \mathbb{Q}_v \mid \|x\|_v
= 1\}$ is open in $\mathbb{Q}_v$. -/
theorem isOpen_adicCompletion_norm_eq_one (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsOpen {x : v.adicCompletion ℚ | ‖x‖ = 1} := by
  have heq : {x : v.adicCompletion ℚ | ‖x‖ = 1} =
      {x : v.adicCompletion ℚ | ‖x‖ < (natGenerator v : ℕ)} ∩
      {x : v.adicCompletion ℚ | ((natGenerator v : ℕ) : ℝ)⁻¹ < ‖x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro hx
      have hp : (1 : ℝ) < (natGenerator v : ℕ) := by
        exact_mod_cast (prime_natGenerator v).one_lt
      refine ⟨hx.symm ▸ hp, hx.symm ▸ inv_lt_one_of_one_lt₀ hp⟩
    · rintro ⟨hhi, hlo⟩
      have hx0 : x ≠ 0 := by
        intro h0
        have hp : (0 : ℝ) < ((natGenerator v : ℕ) : ℝ)⁻¹ :=
          inv_pos.mpr (by exact_mod_cast (prime_natGenerator v).pos)
        rw [h0, norm_zero] at hlo
        exact lt_irrefl 0 (hp.trans hlo)
      have hpow := norm_adicCompletion_rat_eq_natGenerator_zpow v hx0
      set n : ℤ := WithZero.log (Valued.v x)
      have hp : (1 : ℝ) < (natGenerator v : ℕ) := by
        exact_mod_cast (prime_natGenerator v).one_lt
      rw [hpow] at hhi hlo ⊢
      have hn_lt : n < 1 :=
        (zpow_lt_zpow_iff_right₀ hp).mp (by simpa only [zpow_one] using hhi)
      have hn_gt : -1 < n :=
        (zpow_lt_zpow_iff_right₀ hp).mp (by simpa only [zpow_neg_one] using hlo)
      have hn0 : n = 0 := by omega
      rw [hn0, zpow_zero]
  rw [heq]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)

/-- The image of $\mathcal{O}_{\mathbb{Q}, S}^\times$ in $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q},
S})$ is a discrete subgroup. -/
instance discreteTopology_range_ratSUnitEmbed :
    DiscreteTopology (ratSUnitEmbed S_f).range := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  let U : Set (RatSIdele S_f) :=
    {g | |ratRealEquiv (g : RatSAdele S_f).1 - 1| < 1} ∩
      ⋂ v : S_f, {g | ‖(g : RatSAdele S_f).2 v‖ = 1}
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun v ↦ ?_)
    · exact isOpen_lt
        (continuous_abs.comp ((ratRealIsometry.continuous.comp
          (continuous_fst.comp Units.continuous_val)).sub continuous_const))
        continuous_const
    · have hcoord : Continuous (fun g : RatSIdele S_f ↦ (g : RatSAdele S_f).2 v) :=
        (continuous_apply v).comp (continuous_snd.comp Units.continuous_val)
      exact (isOpen_adicCompletion_norm_eq_one v.1).preimage hcoord
  have hpre : ((↑) : (ratSUnitEmbed S_f).range → RatSIdele S_f) ⁻¹' U = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
    constructor
    · rintro ⟨hinf, hfin⟩
      obtain ⟨u, rfl⟩ := hg
      have hfin1 : ∀ v : S_f, ‖(ratSUnitEmbed S_f u : RatSAdele S_f).2 v‖ = 1 := fun v ↦
        Set.mem_iInter.mp hfin v
      have hnorm : ‖(ratSUnitEmbed S_f u : RatSAdele S_f).1‖ = 1 := by
        have hpf := ratSIdeleNormReal_ratSUnitEmbed S_f u
        rw [ratSIdeleNormReal] at hpf
        have hprod1 : (∏ v : S_f, ‖(ratSUnitEmbed S_f u : RatSAdele S_f).2 v‖) = 1 :=
          Finset.prod_eq_one fun v _ ↦ hfin1 v
        rw [hprod1, mul_one] at hpf
        exact hpf
      have hnorm' : |(((u : ℚˣ) : ℚ) : ℝ)| = 1 := by
        simpa [← norm_ratRealEquiv, coe_ratSUnitEmbed, ratRealEquiv_ratSAdeleDiag_fst] using hnorm
      have hinf' : |(((u : ℚˣ) : ℚ) : ℝ) - 1| < 1 := by
        simpa [U, coe_ratSUnitEmbed, ratRealEquiv_ratSAdeleDiag_fst] using hinf
      have hq : (((u : ℚˣ) : ℚ) : ℝ) = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hnorm' with h1 | hneg
        · exact h1
        · exfalso
          rw [hneg] at hinf'
          norm_num at hinf'
      have hu1 : u = 1 := Subtype.ext (Units.ext (Rat.cast_injective (by simpa using hq)))
      rw [hu1, map_one]
    · rintro rfl
      refine ⟨by simp, Set.mem_iInter.mpr fun v ↦ ?_⟩
      change ‖(1 : v.1.adicCompletion ℚ)‖ = 1
      exact norm_one
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

/-- The image of $\mathcal{O}_{\mathbb{Q}, S}^\times$ in $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q},
S})$ is a closed subgroup. -/
theorem isClosed_range_ratSUnitEmbed :
    IsClosed ((ratSUnitEmbed S_f).range : Set (RatSIdele S_f)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The $S$-local idele class group $J_{\mathbb{Q}, S}$ is Hausdorff and regular. -/
instance instT3SpaceRatSIdeleClassGroup : T3Space (RatSIdeleClassGroup S_f) := by
  let _ : IsClosed ((ratSUnitEmbed S_f).range : Set (RatSIdele S_f)) :=
    isClosed_range_ratSUnitEmbed S_f
  infer_instance

/-- The $S$-local adele ring $\mathbb{A}_{\mathbb{Q}, S}$ is second countable. -/
instance instSecondCountableRatSAdele : SecondCountableTopology (RatSAdele S_f) := by
  have : SecondCountableTopology Rat.infinitePlace.Completion :=
    ratRealIsometry.toHomeomorph.secondCountableTopology
  infer_instance

/-- The $S$-local idele group $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}, S})$ is second countable. -/
instance instSecondCountableRatSIdele : SecondCountableTopology (RatSIdele S_f) := by
  have : SecondCountableTopology (RatSAdele S_f)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The $S$-local idele class group norm $\lvert \cdot \rvert_{\mathbb{Q}, S} :
J_{\mathbb{Q}, S} \to \mathbb{R}_{>0}^\times$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_ratSIdeleClassNorm : Continuous (ratSIdeleClassNorm S_f) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  exact continuous_ratSIdeleNorm S_f

/-- The norm-one $S$-local idele class group $J_{\mathbb{Q}, S}^1$ is closed in
$J_{\mathbb{Q}, S}$. -/
theorem isClosed_ratSIdeleClassNormOne :
    IsClosed (ratSIdeleClassNormOne S_f : Set (RatSIdeleClassGroup S_f)) :=
  isClosed_singleton.preimage (continuous_ratSIdeleClassNorm S_f)

/-- **Compactness of $J_{\mathbb{Q}, S}^1$**: the norm-one $S$-local idele class group is a
compact subset of $J_{\mathbb{Q}, S}$. -/
theorem isCompact_ratSIdeleClassNormOne :
    IsCompact (ratSIdeleClassNormOne S_f : Set (RatSIdeleClassGroup S_f)) := by
  -- The compact box `B = {1} × ∏_{v ∈ S_f} 𝒪_v` inside `RatSAdele S_f`.
  let Ofin : Set (RatSFiniteAdele S_f) :=
    Set.univ.pi fun v : S_f ↦ (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))
  have hOfin_compact : IsCompact Ofin := by
    refine isCompact_univ_pi fun v ↦ ?_
    have hrange :
        Set.range ((↑) : v.1.adicCompletionIntegers ℚ → v.1.adicCompletion ℚ) =
          (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ)) :=
      Subtype.range_coe
    rw [← hrange]
    exact isCompact_range continuous_subtype_val
  let B : Set (RatSAdele S_f) := {ratRealEquiv.symm 1} ×ˢ Ofin
  have hB_compact : IsCompact B := isCompact_singleton.prod hOfin_compact
  let K : Set (RatSIdele S_f) :=
    {g | (g : RatSAdele S_f) ∈ B ∧ ((g⁻¹ : RatSIdele S_f) : RatSAdele S_f) ∈ B}
  have hK_compact : IsCompact K :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hB_compact.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB_compact))
  have hsub : (ratSIdeleClassNormOne S_f : Set (RatSIdeleClassGroup S_f)) ⊆
      QuotientGroup.mk '' K := by
    intro c hc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have hg1 : ratSIdeleNormReal S_f g = 1 := by
      have hc' : ratSIdeleNorm S_f g = 1 := by simpa [ratSIdeleClassNormOne] using hc
      simpa [coe_ratSIdeleNorm] using congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) hc'
    obtain ⟨u, hu_inf, hu_fin⟩ := exists_sUnit_mul_canonical S_f g
    set w : RatSIdele S_f := ratSUnitEmbed S_f u * g
    refine ⟨w, ?_, ?_⟩
    · have hw_inf : ratRealEquiv (w : RatSAdele S_f).1 = 1 := by
        rw [hu_inf, hg1]
      have h1 : (w : RatSAdele S_f).1 = ratRealEquiv.symm 1 :=
        ratRealEquiv.injective (by rw [hw_inf, RingEquiv.apply_symm_apply])
      have h1_inv : ((w⁻¹ : RatSIdele S_f) : RatSAdele S_f).1 = ratRealEquiv.symm 1 := by
        apply ratRealEquiv.injective
        have hmul := congrArg (fun x : RatSAdele S_f ↦ ratRealEquiv x.1) w.mul_inv
        rw [Prod.fst_mul, Prod.fst_one, map_mul, map_one, hw_inf, one_mul] at hmul
        rw [RingEquiv.apply_symm_apply]
        exact hmul
      have hfin_mem : ∀ v : S_f,
          (w : RatSAdele S_f).2 v ∈ v.1.adicCompletionIntegers ℚ := by
        intro v
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        exact Valued.toNormedField.norm_le_one_iff.mp (hu_fin v).le
      have hfin_inv_mem : ∀ v : S_f,
          ((w⁻¹ : RatSIdele S_f) : RatSAdele S_f).2 v ∈ v.1.adicCompletionIntegers ℚ := by
        intro v
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        refine Valued.toNormedField.norm_le_one_iff.mp ?_
        have hmul := congrArg (fun x : RatSAdele S_f ↦ ‖x.2 v‖) w.mul_inv
        rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply, norm_mul, norm_one,
          hu_fin v, one_mul] at hmul
        exact hmul.le
      exact ⟨⟨h1, fun v _ ↦ hfin_mem v⟩, ⟨h1_inv, fun v _ ↦ hfin_inv_mem v⟩⟩
    · rw [QuotientGroup.eq]
      refine ⟨u⁻¹, ?_⟩
      simp [w, map_inv, mul_comm]
  exact (hK_compact.image QuotientGroup.continuous_mk).of_isClosed_subset
    (isClosed_ratSIdeleClassNormOne S_f) hsub

/-- The norm-one $S$-local idele class group $J_{\mathbb{Q}, S}^1$ is compact. -/
instance compactSpace_ratSIdeleClassNormOne : CompactSpace (ratSIdeleClassNormOne S_f) :=
  isCompact_iff_compactSpace.mp (isCompact_ratSIdeleClassNormOne S_f)

/-- Every continuous character $\omega : J_{\mathbb{Q}, S}^1 \to \mathbb{C}^\times$ takes values on
the unit circle: $\|\omega(h)\| = 1$ for all $h \in J_{\mathbb{Q}, S}^1$. -/
theorem norm_apply_eq_one_of_ratSIdeleClassNormOneChar
    (ω : RatSIdeleClassNormOneChar S_f) (h : ratSIdeleClassNormOne S_f) :
    ‖((ω h : ℂˣ) : ℂ)‖ = 1 := by
  by_contra hne
  have hpos : 0 < ‖((ω h : ℂˣ) : ℂ)‖ := norm_pos_iff.mpr (ω h).ne_zero
  -- Replacing `h` by `h⁻¹` if necessary yields an element with `‖ω h'‖ > 1`.
  obtain ⟨h', hh'⟩ : ∃ h' : ratSIdeleClassNormOne S_f, 1 < ‖((ω h' : ℂˣ) : ℂ)‖ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨h⁻¹, ?_⟩
      have hinv : ((ω h⁻¹ : ℂˣ) : ℂ) = ((ω h : ℂˣ) : ℂ)⁻¹ := by
        rw [map_inv, Units.val_inv_eq_inv_val]
      rw [hinv, norm_inv]
      exact one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
    · exact ⟨h, hgt⟩
  have hbdd : BddAbove (Set.range fun x : ratSIdeleClassNormOne S_f ↦ ‖((ω x : ℂˣ) : ℂ)‖) :=
    (isCompact_range (continuous_norm.comp (Units.continuous_val.comp ω.continuous))).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨n, hn⟩ :=
    (tendsto_pow_atTop_atTop_of_one_lt hh').eventually (Filter.eventually_gt_atTop B) |>.exists
  have hle : ‖((ω (h' ^ n) : ℂˣ) : ℂ)‖ ≤ B := hB ⟨h' ^ n, rfl⟩
  rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hle
  exact not_lt_of_ge hle hn

/-- The canonical Borel measurable space on $J_{\mathbb{Q}, S}^1$. -/
noncomputable instance instMeasurableSpaceRatSIdeleClassNormOne :
    MeasurableSpace (ratSIdeleClassNormOne S_f) :=
  borel (ratSIdeleClassNormOne S_f)

instance instBorelSpaceRatSIdeleClassNormOne :
    BorelSpace (ratSIdeleClassNormOne S_f) := ⟨rfl⟩

/-- The canonical normalized Haar probability measure on the compact abelian group
$J_{\mathbb{Q}, S}^1$, normalized so that $\mu(J_{\mathbb{Q}, S}^1) = 1$. -/
noncomputable def ratSIdeleClassNormOneHaar :
    MeasureTheory.Measure (ratSIdeleClassNormOne S_f) :=
  MeasureTheory.Measure.haarMeasure
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [interior_univ]⟩

instance isMulLeftInvariant_ratSIdeleClassNormOneHaar :
    (ratSIdeleClassNormOneHaar S_f).IsMulLeftInvariant := by
  unfold ratSIdeleClassNormOneHaar
  infer_instance

instance isMulRightInvariant_ratSIdeleClassNormOneHaar :
    (ratSIdeleClassNormOneHaar S_f).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h : (· * g) = (g * ·) := funext fun x ↦ mul_comm x g
    rw [h]
    exact MeasureTheory.map_mul_left_eq_self (ratSIdeleClassNormOneHaar S_f) g

instance isProbabilityMeasure_ratSIdeleClassNormOneHaar :
    MeasureTheory.IsProbabilityMeasure (ratSIdeleClassNormOneHaar S_f) := by
  refine ⟨?_⟩
  unfold ratSIdeleClassNormOneHaar
  exact MeasureTheory.Measure.haarMeasure_self

end CompactnessAndBounds

section RatSSchwartzSpace

variable (S_f : Finset (HeightOneSpectrum (𝓞 ℚ)))

/-- Elementary tensor $f_\infty \otimes f_f$ on $\mathbb{A}_{\mathbb{Q}, S}$, where
$f_\infty \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and
$f_f \in C_c^\infty(\prod_{v \in S_f} \mathbb{Q}_v, \mathbb{C})$. -/
noncomputable def ratSSchwartzPureTensor
    (f_inf : 𝓢(ℝ, ℂ)) (f_fin : RatSFiniteAdele S_f → ℂ) : RatSAdele S_f → ℂ :=
  fun x ↦ f_inf (ratRealEquiv x.1) * f_fin x.2

@[simp]
theorem ratSSchwartzPureTensor_apply (f_inf : 𝓢(ℝ, ℂ)) (f_fin : RatSFiniteAdele S_f → ℂ)
    (x : RatSAdele S_f) :
    ratSSchwartzPureTensor S_f f_inf f_fin x = f_inf (ratRealEquiv x.1) * f_fin x.2 := rfl

/-- The Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ as the complex linear
span of elementary tensors $f_\infty \otimes f_f$ with $f_\infty \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ and $f_f \in C_c^\infty(\prod_{v \in S_f} \mathbb{Q}_v, \mathbb{C})$. -/
noncomputable def RatSSchwartz : Submodule ℂ (RatSAdele S_f → ℂ) :=
  Submodule.span ℂ
    {F : RatSAdele S_f → ℂ | ∃ (f_inf : 𝓢(ℝ, ℂ)) (f_fin : RatSFiniteAdele S_f → ℂ),
      f_fin ∈ TauCeti.localSchwartz (RatSFiniteAdele S_f) ∧
      F = ratSSchwartzPureTensor S_f f_inf f_fin}

/-- An elementary tensor of a real Schwartz function and a locally constant compactly supported
finite-adelic function belongs to $\mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$. -/
theorem ratSSchwartzPureTensor_mem {f_inf : 𝓢(ℝ, ℂ)} {f_fin : RatSFiniteAdele S_f → ℂ}
    (hfin : f_fin ∈ TauCeti.localSchwartz (RatSFiniteAdele S_f)) :
    ratSSchwartzPureTensor S_f f_inf f_fin ∈ RatSSchwartz S_f :=
  Submodule.subset_span ⟨f_inf, f_fin, hfin, rfl⟩

/-- Every $S$-local Schwartz--Bruhat function $f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ is
continuous on $\mathbb{A}_{\mathbb{Q}, S}$. -/
theorem RatSSchwartz.continuous {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f) :
    Continuous f := by
  refine Submodule.span_induction (p := fun g _ ↦ Continuous g) ?_ continuous_const
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun c _ _ hf ↦ continuous_const.smul hf) hf
  rintro _ ⟨f_inf, f_fin, hfin, rfl⟩
  exact (f_inf.continuous.comp (ratRealIsometry.continuous.comp continuous_fst)).mul
    (hfin.1.continuous.comp continuous_snd)

/-- **Uniform domination for $S$-local Schwartz--Bruhat functions**: for every
$f \in \mathcal{S}(\mathbb{A}_{\mathbb{Q}, S})$ and every decay exponent $N \in \mathbb{N}$, there
exist nonnegative prime-power support bounds $r : S_f \to \mathbb{N}$ and constants $C, A > 0$ such
that:
1. $f(x_\infty, x_f) = 0$ whenever $\|x_v\|_v > p_v^{r_v}$ for some $v \in S_f$;
2. $\|f(x)\| \le C$ for all $x \in \mathbb{A}_{\mathbb{Q}, S}$;
3. $\|f(x)\| \le A \cdot \|x_\infty\|_\infty^{-N}$ whenever $\|x_\infty\|_\infty \ge 1$. -/
theorem RatSSchwartz.exists_domination {f : RatSAdele S_f → ℂ} (hf : f ∈ RatSSchwartz S_f)
    (N : ℕ) :
    ∃ (r : S_f → ℕ) (C A : ℝ), 0 < C ∧ 0 < A ∧
      (∀ x : RatSAdele S_f,
        (∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) < ‖x.2 v‖) → f x = 0) ∧
      (∀ x : RatSAdele S_f, ‖f x‖ ≤ C) ∧
      (∀ x : RatSAdele S_f, 1 ≤ ‖x.1‖ → ‖f x‖ ≤ A * ‖x.1‖ ^ (-(N : ℝ))) := by
  refine Submodule.span_induction
    (p := fun g _ ↦
      ∃ (r : S_f → ℕ) (C A : ℝ), 0 < C ∧ 0 < A ∧
        (∀ x : RatSAdele S_f,
          (∃ v : S_f, ((natGenerator v.1 : ℕ) : ℝ) ^ (r v) < ‖x.2 v‖) → g x = 0) ∧
        (∀ x : RatSAdele S_f, ‖g x‖ ≤ C) ∧
        (∀ x : RatSAdele S_f, 1 ≤ ‖x.1‖ → ‖g x‖ ≤ A * ‖x.1‖ ^ (-(N : ℝ))))
    ?_ ?_ ?_ ?_ hf
  · -- Elementary tensor `f_inf ⊗ f_fin`.
    rintro _ ⟨f_inf, f_fin, hfin, rfl⟩
    obtain ⟨r, hr⟩ := exists_norm_le_natGenerator_pow_of_isCompact S_f hfin.2
    have hfin_bdd : ∃ B : ℝ, 0 < B ∧ ∀ y : RatSFiniteAdele S_f, ‖f_fin y‖ ≤ B := by
      have hcomp : IsCompact ((fun y ↦ ‖f_fin y‖) '' tsupport f_fin) :=
        hfin.2.image (continuous_norm.comp hfin.1.continuous)
      obtain ⟨M, hM⟩ := hcomp.bddAbove
      refine ⟨max M 0 + 1, by positivity, fun y ↦ ?_⟩
      by_cases hy : y ∈ tsupport f_fin
      · exact (hM ⟨y, hy, rfl⟩).trans (by linarith [le_max_left M 0])
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        positivity
    obtain ⟨B, hB_pos, hB⟩ := hfin_bdd
    let M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f_inf + 1
    let M_N : ℝ := SchwartzMap.seminorm ℝ N 0 f_inf + 1
    have hM₀_pos : 0 < M₀ := by
      have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f_inf := apply_nonneg _ _
      linarith
    have hM_N_pos : 0 < M_N := by
      have h0 : 0 ≤ SchwartzMap.seminorm ℝ N 0 f_inf := apply_nonneg _ _
      linarith
    refine ⟨r, M₀ * B, M_N * B, mul_pos hM₀_pos hB_pos, mul_pos hM_N_pos hB_pos, ?_, ?_, ?_⟩
    · intro x ⟨v, hv⟩
      have hnot : x.2 ∉ tsupport f_fin := fun hmem ↦
        not_le_of_gt hv (hr x.2 hmem v)
      simp [ratSSchwartzPureTensor, image_eq_zero_of_notMem_tsupport hnot]
    · intro x
      rw [ratSSchwartzPureTensor, norm_mul]
      have h1 : ‖f_inf (ratRealEquiv x.1)‖ ≤ M₀ :=
        (SchwartzMap.norm_le_seminorm ℝ f_inf (ratRealEquiv x.1)).trans (by linarith)
      exact mul_le_mul h1 (hB x.2) (norm_nonneg _) hM₀_pos.le
    · intro x hx
      rw [ratSSchwartzPureTensor, norm_mul]
      have hxpos : 0 < ‖x.1‖ := lt_of_lt_of_le zero_lt_one hx
      have hpow : ‖x.1‖ ^ N * ‖f_inf (ratRealEquiv x.1)‖ ≤ M_N := by
        have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ f_inf N (ratRealEquiv x.1)
        rw [Real.norm_eq_abs, norm_ratRealEquiv] at h
        linarith
      have hinf_le : ‖f_inf (ratRealEquiv x.1)‖ ≤ M_N * ‖x.1‖ ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg hxpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
        rw [le_div_iff₀ (pow_pos hxpos N), mul_comm]
        exact hpow
      have hmul := mul_le_mul hinf_le (hB x.2) (norm_nonneg _) (by positivity)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  · -- Zero function.
    refine ⟨fun _ ↦ 0, 1, 1, one_pos, one_pos, fun _ _ ↦ rfl, fun _ ↦ by simp, fun x hx ↦ ?_⟩
    have hxpos : 0 < ‖x.1‖ := lt_of_lt_of_le zero_lt_one hx
    simp only [Pi.zero_apply, norm_zero, one_mul]
    exact Real.rpow_nonneg hxpos.le _
  · -- Sum `g₁ + g₂`.
    rintro g₁ g₂ _ _ ⟨r₁, C₁, A₁, hC₁, hA₁, hsupp₁, hbdd₁, hdec₁⟩
      ⟨r₂, C₂, A₂, hC₂, hA₂, hsupp₂, hbdd₂, hdec₂⟩
    refine ⟨fun v ↦ max (r₁ v) (r₂ v), C₁ + C₂, A₁ + A₂, add_pos hC₁ hC₂, add_pos hA₁ hA₂,
      ?_, ?_, ?_⟩
    · intro x ⟨v, hv⟩
      have hp : (1 : ℝ) ≤ (natGenerator v.1 : ℕ) := by
        exact_mod_cast (prime_natGenerator v.1).one_lt.le
      have h1 : ((natGenerator v.1 : ℕ) : ℝ) ^ (r₁ v) < ‖x.2 v‖ :=
        lt_of_le_of_lt (pow_le_pow_right₀ hp (le_max_left _ _)) hv
      have h2 : ((natGenerator v.1 : ℕ) : ℝ) ^ (r₂ v) < ‖x.2 v‖ :=
        lt_of_le_of_lt (pow_le_pow_right₀ hp (le_max_right _ _)) hv
      simp [hsupp₁ x ⟨v, h1⟩, hsupp₂ x ⟨v, h2⟩]
    · intro x
      exact (norm_add_le _ _).trans (add_le_add (hbdd₁ x) (hbdd₂ x))
    · intro x hx
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hdec₁ x hx) (hdec₂ x hx))
  · -- Scalar multiple `c • g`.
    rintro c g _ ⟨r, C, A, hC, hA, hsupp, hbdd, hdec⟩
    have hc : 0 < ‖c‖ + 1 := by positivity
    refine ⟨r, (‖c‖ + 1) * C, (‖c‖ + 1) * A, mul_pos hc hC, mul_pos hc hA, ?_, ?_, ?_⟩
    · intro x hx
      simp [hsupp x hx]
    · intro x
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul (by linarith) (hbdd x) (norm_nonneg _) hc.le
    · intro x hx
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul (by linarith) (hdec x hx) (norm_nonneg _) hc.le

end RatSSchwartzSpace

end NumberField.AdelicTheta
