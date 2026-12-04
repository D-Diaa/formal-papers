module

public import PaperLib.AlgebraicGeometry.Moduli.ProjectiveCharts
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ArtinTorsorLift

/-!
# Inductive Formal Deformation Lifting on Two Affine Charts

This module implements Pillar 2 of the Hartshorne–Hirschowitz unobstructed nodal smoothing proof:
given two locally regular chart ideals `I₀, I₁ ◁ k[y₀, …, y_{r-1}]` whose localizations away
from `y₀` are identified by `projChartOverlapEquiv k r`, a glued pair of first-order normal
sections `(ξ₀, ξ₁)`, and two-chart Čech surjectivity `TwoChartNormalCechSurj I₀ I₁ hglue`, we
lift `(firstOrderLift I₀ ξ₀, firstOrderLift I₁ ξ₁)` inductively to a compatible infinite family
of flat lifts `I_{0,n}, I_{1,n} ◁ A_n[y₀, …, y_{r-1}]` (`n : ℕ`) that glue on the nose on
`Localization.Away (X 0)` at every order `n`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.Moduli

universe u

/-! ### Section 1: Normal Section Transport and Localization -/

section NormalTransport

/-- Transport a normal section `ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I` across a ring equivalence
`e : R ≃+* S` carrying `I` to `J` (`I.map e.toRingHom = J`). -/
def equivNormalSection {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    J.Cotangent →ₗ[S ⧸ J] S ⧸ J := by
  let qEquiv : (R ⧸ I) ≃+* (S ⧸ J) := Ideal.quotientEquiv I J e hIJ.symm
  have hmem : ∀ y : J, e.symm y.1 ∈ I := fun y => by
    have h1 : y.1 ∈ I.map e.toRingHom := hIJ.symm ▸ y.2
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at h1
    obtain ⟨x, hx, hxy⟩ := h1
    have : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
    exact this ▸ hx
  let f : J →ₗ[S] (S ⧸ J) :=
    { toFun := fun y => qEquiv (ξ (I.toCotangent ⟨e.symm y.1, hmem y⟩))
      map_add' := fun y₁ y₂ => by
        have hsub : (⟨e.symm (y₁ + y₂).1, hmem (y₁ + y₂)⟩ : I) =
            ⟨e.symm y₁.1, hmem y₁⟩ + ⟨e.symm y₂.1, hmem y₂⟩ :=
          Subtype.ext (map_add e.symm y₁.1 y₂.1)
        rw [hsub, map_add, map_add, map_add]
      map_smul' := fun s y => by
        have hsub : (⟨e.symm (s • y).1, hmem (s • y)⟩ : I) =
            (e.symm s) • (⟨e.symm y.1, hmem y⟩ : I) :=
          Subtype.ext (map_mul e.symm s y.1)
        rw [hsub, map_smul, ← algebraMap_smul (R ⧸ I) (e.symm s)]
        change qEquiv (ξ ((Ideal.Quotient.mk I (e.symm s)) •
            I.toCotangent ⟨e.symm y.1, hmem y⟩)) =
          s • qEquiv (ξ (I.toCotangent ⟨e.symm y.1, hmem y⟩))
        rw [LinearMap.map_smul, smul_eq_mul, map_mul]
        have hq : qEquiv (Ideal.Quotient.mk I (e.symm s)) = Ideal.Quotient.mk J s := by
          change Ideal.Quotient.mk J (e (e.symm s)) = Ideal.Quotient.mk J s
          rw [e.apply_symm_apply]
        rw [hq]
        rfl }
  have hf_mul : ∀ y₁ y₂ : J, f (y₁ * y₂) = 0 := fun y₁ y₂ => by
    change qEquiv (ξ (I.toCotangent ⟨e.symm (y₁.1 * y₂.1), hmem (y₁ * y₂)⟩)) = 0
    have hsub : (⟨e.symm (y₁.1 * y₂.1), hmem (y₁ * y₂)⟩ : I) =
        ⟨e.symm y₁.1, hmem y₁⟩ * ⟨e.symm y₂.1, hmem y₂⟩ :=
      Subtype.ext (map_mul e.symm y₁.1 y₂.1)
    rw [hsub, (Ideal.toCotangent_eq_zero _ _).mpr (by
      rw [pow_two]; exact Ideal.mul_mem_mul (hmem y₁) (hmem y₂)), map_zero, map_zero]
  let g : J.Cotangent →ₗ[S] (S ⧸ J) := Ideal.Cotangent.lift f hf_mul
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a z => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact g.map_smul s z }

@[simp]
lemma equivNormalSection_apply_toCotangent {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (a : I) :
    equivNormalSection e hIJ ξ
        (J.toCotangent ⟨e a.1, hIJ ▸ Ideal.mem_map_of_mem e.toRingHom a.2⟩) =
      Ideal.quotientEquiv I J e hIJ.symm (ξ (I.toCotangent a)) := by
  change Ideal.quotientEquiv I J e hIJ.symm
      (ξ (I.toCotangent ⟨e.symm (e a.1), _⟩)) =
    Ideal.quotientEquiv I J e hIJ.symm (ξ (I.toCotangent a))
  congr 3
  exact Subtype.ext (e.symm_apply_apply a.1)

private lemma cotangent_exists_preimage {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J) (z : J.Cotangent) :
    ∃ a : I, z = J.toCotangent ⟨e a.1, hIJ ▸ Ideal.mem_map_of_mem e.toRingHom a.2⟩ := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := J.toCotangent_surjective z
  have hy' : y ∈ I.map e.toRingHom := hIJ.symm ▸ hy
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hy'
  obtain ⟨x, hx, hxy⟩ := hy'
  exact ⟨⟨x, hx⟩, congrArg J.toCotangent (Subtype.ext hxy.symm)⟩

@[simp]
lemma equivNormalSection_zero {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J) :
    equivNormalSection e hIJ (0 : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) = 0 := by
  ext z
  obtain ⟨a, rfl⟩ := cotangent_exists_preimage e hIJ z
  rw [equivNormalSection_apply_toCotangent e hIJ 0 a]
  simp

@[simp]
lemma equivNormalSection_add {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (ξ₁ ξ₂ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection e hIJ (ξ₁ + ξ₂) =
      equivNormalSection e hIJ ξ₁ + equivNormalSection e hIJ ξ₂ := by
  ext z
  obtain ⟨a, rfl⟩ := cotangent_exists_preimage e hIJ z
  rw [LinearMap.add_apply, equivNormalSection_apply_toCotangent e hIJ (ξ₁ + ξ₂) a,
    equivNormalSection_apply_toCotangent e hIJ ξ₁ a,
    equivNormalSection_apply_toCotangent e hIJ ξ₂ a, LinearMap.add_apply, map_add]

@[simp]
lemma equivNormalSection_sub {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (ξ₁ ξ₂ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection e hIJ (ξ₁ - ξ₂) =
      equivNormalSection e hIJ ξ₁ - equivNormalSection e hIJ ξ₂ := by
  ext z
  obtain ⟨a, rfl⟩ := cotangent_exists_preimage e hIJ z
  rw [LinearMap.sub_apply, equivNormalSection_apply_toCotangent e hIJ (ξ₁ - ξ₂) a,
    equivNormalSection_apply_toCotangent e hIJ ξ₁ a,
    equivNormalSection_apply_toCotangent e hIJ ξ₂ a, LinearMap.sub_apply, map_sub]

lemma equivNormalSection_trans {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) (hIJ : I.map e₁.toRingHom = J)
    (hJK : J.map e₂.toRingHom = K) (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection e₂ hJK (equivNormalSection e₁ hIJ ξ) =
      equivNormalSection (e₁.trans e₂) (by
        rw [RingEquiv.toRingHom_trans', ← Ideal.map_map, hIJ, hJK]) ξ := by
  have hIK : I.map (e₁.trans e₂).toRingHom = K := by
    rw [RingEquiv.toRingHom_trans', ← Ideal.map_map, hIJ, hJK]
  ext z
  obtain ⟨⟨w, hw⟩, rfl⟩ := K.toCotangent_surjective z
  have hw' : w ∈ J.map e₂.toRingHom := hJK.symm ▸ hw
  rw [Ideal.mem_map_iff_of_surjective e₂.toRingHom e₂.surjective] at hw'
  obtain ⟨y, hy, hyw⟩ := hw'
  have hy' : y ∈ I.map e₁.toRingHom := hIJ.symm ▸ hy
  rw [Ideal.mem_map_iff_of_surjective e₁.toRingHom e₁.surjective] at hy'
  obtain ⟨x, hx, hxy⟩ := hy'
  have hxJ : e₁ x ∈ J := hIJ ▸ Ideal.mem_map_of_mem e₁.toRingHom hx
  have hxK : (e₁.trans e₂) x ∈ K := hIK ▸ Ideal.mem_map_of_mem (e₁.trans e₂).toRingHom hx
  have hsub : (⟨w, hw⟩ : K) = ⟨(e₁.trans e₂) x, hxK⟩ :=
    Subtype.ext (show w = (e₁.trans e₂) x from by rw [← hyw, ← hxy]; rfl)
  rw [hsub]
  have h1 := equivNormalSection_apply_toCotangent e₂ hJK (equivNormalSection e₁ hIJ ξ)
    ⟨e₁ x, hxJ⟩
  rw [equivNormalSection_apply_toCotangent e₁ hIJ ξ ⟨x, hx⟩] at h1
  have h2 := equivNormalSection_apply_toCotangent (e₁.trans e₂) hIK ξ ⟨x, hx⟩
  refine h1.trans (Eq.trans ?_ h2.symm)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ξ (I.toCotangent ⟨x, hx⟩))
  rw [← hr]
  rfl

lemma quotientEquiv_refl_apply {R : Type u} [CommRing R] (I : Ideal R)
    (h : I = I.map (RingEquiv.refl R).toRingHom) (x : R ⧸ I) :
    Ideal.quotientEquiv I I (RingEquiv.refl R) h x = x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma equivNormalSection_congr_equiv {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} {e₁ e₂ : R ≃+* S} (he : ∀ x, e₁ x = e₂ x)
    (hIJ₁ : I.map e₁.toRingHom = J) (hIJ₂ : I.map e₂.toRingHom = J)
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection e₁ hIJ₁ ξ = equivNormalSection e₂ hIJ₂ ξ := by
  have h : e₁ = e₂ := RingEquiv.ext he
  subst h
  rfl

lemma equivNormalSection_refl {R : Type u} [CommRing R] (I : Ideal R)
    (h : I.map (RingEquiv.refl R).toRingHom = I) (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection (RingEquiv.refl R) h ξ = ξ := by
  ext z
  obtain ⟨a, rfl⟩ := I.toCotangent_surjective z
  have h1 := equivNormalSection_apply_toCotangent (RingEquiv.refl R) h ξ a
  simpa only [RingEquiv.refl_apply, Subtype.coe_eta, quotientEquiv_refl_apply] using h1

lemma equivNormalSection_symm_apply {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (hJI : J.map e.symm.toRingHom = I) (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) :
    equivNormalSection e.symm hJI (equivNormalSection e hIJ ξ) = ξ := by
  have hid : I.map (RingEquiv.refl R).toRingHom = I := by simp
  rw [equivNormalSection_trans,
    equivNormalSection_congr_equiv (e₂ := RingEquiv.refl R)
      (fun x => e.symm_apply_apply x) _ hid,
    equivNormalSection_refl]

/-- Every element of `I.map (algebraMap R (Localization.Away s))` can be written as `loc a / s^d`
with `a ∈ I`. -/
lemma locNormalSection_rep {R : Type u} [CommRing R] (I : Ideal R) (s : R)
    (z : I.map (algebraMap R (Localization.Away s))) :
    ∃ (a : I) (d : ℕ),
      z.1 = algebraMap R (Localization.Away s) a.1 * IsLocalization.Away.invSelf s ^ d := by
  let loc : R →+* Localization.Away s := algebraMap R (Localization.Away s)
  let I_loc : Ideal (Localization.Away s) := I.map loc
  obtain ⟨⟨a, ⟨_, d, rfl⟩⟩, hza⟩ := IsLocalization.surj (Submonoid.powers s) z.1
  dsimp only at hza
  have ha_loc : loc a ∈ I_loc := by
    rw [← hza]
    exact Ideal.mul_mem_right _ I_loc z.2
  have ha_pow : ∃ m : ℕ, s ^ m * a ∈ I := by
    have hmem : ∀ w ∈ I_loc, ∃ (b : R) (k : ℕ), b ∈ I ∧ w * loc (s ^ k) = loc b := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, 0, hb, by simp⟩
      · exact ⟨0, 0, I.zero_mem, by simp⟩
      · rintro w₁ w₂ _ _ ⟨b₁, k₁, hb₁, h₁⟩ ⟨b₂, k₂, hb₂, h₂⟩
        refine ⟨s ^ k₂ * b₁ + s ^ k₁ * b₂, k₁ + k₂,
          add_mem (I.mul_mem_left _ hb₁) (I.mul_mem_left _ hb₂), ?_⟩
        rw [add_mul, pow_add, map_mul, ← mul_assoc, h₁,
          mul_comm (loc (s ^ k₁)) (loc (s ^ k₂)), ← mul_assoc, h₂,
          map_add, map_mul, map_mul, mul_comm (loc (s ^ k₂)), mul_comm (loc (s ^ k₁))]
      · rintro c w _ ⟨b, k, hb, hw'⟩
        obtain ⟨⟨p, ⟨_, j, rfl⟩⟩, hcp⟩ := IsLocalization.surj (Submonoid.powers s) c
        dsimp only at hcp
        refine ⟨p * b, j + k, I.mul_mem_left p hb, ?_⟩
        have h1 : c * w * loc (s ^ (j + k)) = (c * loc (s ^ j)) * (w * loc (s ^ k)) := by
          rw [pow_add, map_mul]; ring
        rw [smul_eq_mul, h1, hcp, hw', map_mul]
    obtain ⟨b, k, hb, hbk⟩ := hmem (loc a) ha_loc
    have heq : loc (a * s ^ k) = loc b := by rw [map_mul]; exact hbk
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp heq
    dsimp only at hn
    refine ⟨n + k, ?_⟩
    have h2 : s ^ (n + k) * a = s ^ n * b := by
      rw [pow_add, mul_assoc, mul_comm (s ^ k)]
      exact hn
    rw [h2]
    exact I.mul_mem_left _ hb
  obtain ⟨m, hm⟩ := ha_pow
  refine ⟨⟨s ^ m * a, hm⟩, m + d, ?_⟩
  have h1 := congrArg (· * IsLocalization.Away.invSelf s ^ d) hza
  rw [mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf s,
    one_pow, mul_one] at h1
  rw [h1, map_mul, map_pow, pow_add, ← mul_assoc, mul_comm (loc s ^ m), mul_assoc,
    mul_assoc, ← mul_assoc (loc s ^ m), ← mul_pow, IsLocalization.Away.mul_invSelf s,
    one_pow, one_mul]

/-- Well-definedness of `locNormalSection` on fraction representatives `loc a / s^d`. -/
lemma locNormalSection_wd {R : Type u} [CommRing R] {I : Ideal R}
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (s : R) (a₁ a₂ : I) (d₁ d₂ : ℕ)
    (heq : algebraMap R (Localization.Away s) a₁.1 * IsLocalization.Away.invSelf s ^ d₁ =
      algebraMap R (Localization.Away s) a₂.1 * IsLocalization.Away.invSelf s ^ d₂) :
    let loc := algebraMap R (Localization.Away s)
    let I_loc := I.map loc
    let qBase : (R ⧸ I) →+* (Localization.Away s ⧸ I_loc) :=
      Ideal.Quotient.lift I ((Ideal.Quotient.mk I_loc).comp loc) fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem loc hx
    let u := Ideal.Quotient.mk I_loc (IsLocalization.Away.invSelf s)
    qBase (ξ (I.toCotangent a₁)) * u ^ d₁ = qBase (ξ (I.toCotangent a₂)) * u ^ d₂ := by
  intro loc I_loc qBase u
  have hu_mul : qBase (Ideal.Quotient.mk I s) * u = 1 := by
    change Ideal.Quotient.mk I_loc (loc s) *
        Ideal.Quotient.mk I_loc (IsLocalization.Away.invSelf s) = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf s, map_one]
  have hmul := congrArg (· * loc (s ^ (d₁ + d₂))) heq
  have hsimp : ∀ (x : R) (d e : ℕ),
      loc x * IsLocalization.Away.invSelf s ^ d * loc (s ^ (d + e)) = loc (s ^ e * x) := by
    intro x d e
    rw [pow_add, map_mul, map_pow, map_pow, ← mul_assoc, mul_assoc (loc x),
      ← mul_pow, mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf s,
      one_pow, mul_one, map_mul, map_pow, mul_comm]
  have hsimp2 : ∀ (x : R) (d e : ℕ),
      loc x * IsLocalization.Away.invSelf s ^ e * loc (s ^ (d + e)) = loc (s ^ d * x) := by
    intro x d e
    rw [add_comm d e]
    exact hsimp x e d
  rw [hsimp a₁.1 d₁ d₂, hsimp2 a₂.1 d₁ d₂] at hmul
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp hmul
  dsimp only at hm
  have hcot : (Ideal.Quotient.mk I (s ^ (m + d₂))) • I.toCotangent a₁ =
      (Ideal.Quotient.mk I (s ^ (m + d₁))) • I.toCotangent a₂ := by
    change I.toCotangent ((s ^ (m + d₂)) • a₁) = I.toCotangent ((s ^ (m + d₁)) • a₂)
    congr 1
    apply Subtype.ext
    change s ^ (m + d₂) * a₁.1 = s ^ (m + d₁) * a₂.1
    rw [pow_add, pow_add, mul_assoc, mul_assoc]
    exact hm
  have hξ := congrArg (fun x => qBase (ξ x)) hcot
  rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at hξ
  have hcancel := congrArg (· * u ^ (m + d₁ + d₂)) hξ
  have hpow : ∀ (v : Localization.Away s ⧸ I_loc) (a b : ℕ),
      qBase (Ideal.Quotient.mk I s) ^ a * v * u ^ (a + b) = v * u ^ b := by
    intro v a b
    rw [pow_add, mul_comm (qBase _ ^ a) v, mul_assoc, ← mul_assoc (qBase _ ^ a),
      ← mul_pow, hu_mul, one_pow, one_mul]
  have hL : qBase (Ideal.Quotient.mk I s) ^ (m + d₂) * qBase (ξ (I.toCotangent a₁)) *
      u ^ (m + d₁ + d₂) = qBase (ξ (I.toCotangent a₁)) * u ^ d₁ := by
    have : m + d₁ + d₂ = (m + d₂) + d₁ := by omega
    rw [this]
    exact hpow _ (m + d₂) d₁
  have hR : qBase (Ideal.Quotient.mk I s) ^ (m + d₁) * qBase (ξ (I.toCotangent a₂)) *
      u ^ (m + d₁ + d₂) = qBase (ξ (I.toCotangent a₂)) * u ^ d₂ :=
    hpow _ (m + d₁) d₂
  rw [hL, hR] at hcancel
  exact hcancel

/-- Localization of a normal section `ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I` away from `s`. -/
def locNormalSection {R : Type u} [CommRing R] {I : Ideal R}
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (s : R) :
    (I.map (algebraMap R (Localization.Away s))).Cotangent
      →ₗ[Localization.Away s ⧸ I.map (algebraMap R (Localization.Away s))]
    (Localization.Away s ⧸ I.map (algebraMap R (Localization.Away s))) := by
  classical
  let loc : R →+* Localization.Away s := algebraMap R (Localization.Away s)
  let I_loc : Ideal (Localization.Away s) := I.map loc
  let B_loc := Localization.Away s ⧸ I_loc
  let qBase : (R ⧸ I) →+* B_loc :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk I_loc).comp loc) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem loc hx
  let u : B_loc := Ideal.Quotient.mk I_loc (IsLocalization.Away.invSelf s)
  have hu_mul : qBase (Ideal.Quotient.mk I s) * u = 1 := by
    change Ideal.Quotient.mk I_loc (loc s) *
        Ideal.Quotient.mk I_loc (IsLocalization.Away.invSelf s) = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf s, map_one]
  let toFun : I_loc → B_loc := fun z =>
    qBase (ξ (I.toCotangent (locNormalSection_rep I s z).choose)) *
      u ^ (locNormalSection_rep I s z).choose_spec.choose
  have hval : ∀ (z : I_loc) (a : I) (d : ℕ),
      z.1 = loc a.1 * IsLocalization.Away.invSelf s ^ d →
      toFun z = qBase (ξ (I.toCotangent a)) * u ^ d := fun z a d hzd =>
    locNormalSection_wd ξ s _ a _ d
      ((locNormalSection_rep I s z).choose_spec.choose_spec.symm.trans hzd)
  let f : I_loc →ₗ[Localization.Away s] B_loc :=
    { toFun := toFun
      map_add' := fun z₁ z₂ => by
        obtain ⟨a₁, d₁, hz₁⟩ := locNormalSection_rep I s z₁
        obtain ⟨a₂, d₂, hz₂⟩ := locNormalSection_rep I s z₂
        rw [hval z₁ a₁ d₁ hz₁, hval z₂ a₂ d₂ hz₂]
        let a : I := ⟨s ^ d₂ * a₁.1 + s ^ d₁ * a₂.1,
          add_mem (I.mul_mem_left _ a₁.2) (I.mul_mem_left _ a₂.2)⟩
        have hsum : (z₁ + z₂).1 = loc a.1 * IsLocalization.Away.invSelf s ^ (d₁ + d₂) := by
          change z₁.1 + z₂.1 = _
          rw [hz₁, hz₂, map_add, map_mul, map_mul, add_mul, pow_add]
          have h1 : loc (s ^ d₂) * loc a₁.1 *
              (IsLocalization.Away.invSelf s ^ d₁ * IsLocalization.Away.invSelf s ^ d₂) =
              loc a₁.1 * IsLocalization.Away.invSelf s ^ d₁ := by
            calc loc (s ^ d₂) * loc a₁.1 *
                  (IsLocalization.Away.invSelf s ^ d₁ * IsLocalization.Away.invSelf s ^ d₂)
                = loc a₁.1 * IsLocalization.Away.invSelf s ^ d₁ *
                    (loc s * IsLocalization.Away.invSelf s) ^ d₂ := by
                  rw [map_pow, mul_pow]; ring
              _ = loc a₁.1 * IsLocalization.Away.invSelf s ^ d₁ := by
                  rw [IsLocalization.Away.mul_invSelf s, one_pow, mul_one]
          have h2 : loc (s ^ d₁) * loc a₂.1 *
              (IsLocalization.Away.invSelf s ^ d₁ * IsLocalization.Away.invSelf s ^ d₂) =
              loc a₂.1 * IsLocalization.Away.invSelf s ^ d₂ := by
            calc loc (s ^ d₁) * loc a₂.1 *
                  (IsLocalization.Away.invSelf s ^ d₁ * IsLocalization.Away.invSelf s ^ d₂)
                = loc a₂.1 * IsLocalization.Away.invSelf s ^ d₂ *
                    (loc s * IsLocalization.Away.invSelf s) ^ d₁ := by
                  rw [map_pow, mul_pow]; ring
              _ = loc a₂.1 * IsLocalization.Away.invSelf s ^ d₂ := by
                  rw [IsLocalization.Away.mul_invSelf s, one_pow, mul_one]
          rw [h1, h2]
        rw [hval (z₁ + z₂) a (d₁ + d₂) hsum]
        have ha_eq : a = (s ^ d₂) • a₁ + (s ^ d₁) • a₂ := Subtype.ext rfl
        rw [ha_eq, map_add, map_smul, map_smul, ← algebraMap_smul (R ⧸ I) (s ^ d₂),
          ← algebraMap_smul (R ⧸ I) (s ^ d₁), map_add, LinearMap.map_smul, LinearMap.map_smul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        change (qBase (Ideal.Quotient.mk I (s ^ d₂)) * qBase (ξ (I.toCotangent a₁)) +
          qBase (Ideal.Quotient.mk I (s ^ d₁)) * qBase (ξ (I.toCotangent a₂))) * u ^ (d₁ + d₂) = _
        rw [map_pow, map_pow, map_pow, map_pow, add_mul, pow_add]
        have h1 : qBase (Ideal.Quotient.mk I s) ^ d₂ * qBase (ξ (I.toCotangent a₁)) *
            (u ^ d₁ * u ^ d₂) = qBase (ξ (I.toCotangent a₁)) * u ^ d₁ := by
          calc qBase (Ideal.Quotient.mk I s) ^ d₂ * qBase (ξ (I.toCotangent a₁)) *
                (u ^ d₁ * u ^ d₂)
              = qBase (ξ (I.toCotangent a₁)) * u ^ d₁ *
                  (qBase (Ideal.Quotient.mk I s) * u) ^ d₂ := by rw [mul_pow]; ring
            _ = qBase (ξ (I.toCotangent a₁)) * u ^ d₁ := by
                rw [hu_mul, one_pow, mul_one]
        have h2 : qBase (Ideal.Quotient.mk I s) ^ d₁ * qBase (ξ (I.toCotangent a₂)) *
            (u ^ d₁ * u ^ d₂) = qBase (ξ (I.toCotangent a₂)) * u ^ d₂ := by
          calc qBase (Ideal.Quotient.mk I s) ^ d₁ * qBase (ξ (I.toCotangent a₂)) *
                (u ^ d₁ * u ^ d₂)
              = qBase (ξ (I.toCotangent a₂)) * u ^ d₂ *
                  (qBase (Ideal.Quotient.mk I s) * u) ^ d₁ := by rw [mul_pow]; ring
            _ = qBase (ξ (I.toCotangent a₂)) * u ^ d₂ := by
                rw [hu_mul, one_pow, mul_one]
        rw [h1, h2]
      map_smul' := fun c z => by
        obtain ⟨a, d, hz⟩ := locNormalSection_rep I s z
        obtain ⟨⟨p, ⟨_, e, rfl⟩⟩, hcp⟩ := IsLocalization.surj (Submonoid.powers s) c
        dsimp only at hcp
        have hc_eq : c = loc p * IsLocalization.Away.invSelf s ^ e := by
          have h1 := congrArg (· * IsLocalization.Away.invSelf s ^ e) hcp
          rw [mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf s,
            one_pow, mul_one] at h1
          exact h1
        have hcz : (c • z).1 = loc (p * a.1) * IsLocalization.Away.invSelf s ^ (e + d) := by
          change c * z.1 = _
          rw [hc_eq, hz, map_mul, pow_add]
          ring
        rw [hval (c • z) (p • a) (e + d) hcz, hval z a d hz]
        rw [map_smul, ← algebraMap_smul (R ⧸ I) p, LinearMap.map_smul, smul_eq_mul, map_mul,
          pow_add]
        change qBase (Ideal.Quotient.mk I p) * qBase (ξ (I.toCotangent a)) * (u ^ e * u ^ d) =
          Ideal.Quotient.mk I_loc c * (qBase (ξ (I.toCotangent a)) * u ^ d)
        have hmk_c : Ideal.Quotient.mk I_loc c = qBase (Ideal.Quotient.mk I p) * u ^ e := by
          rw [hc_eq, map_mul, map_pow]
          rfl
        rw [hmk_c]
        ring }
  have hf_mul : ∀ z₁ z₂ : I_loc, f (z₁ * z₂) = 0 := fun z₁ z₂ => by
    obtain ⟨a₁, d₁, hz₁⟩ := locNormalSection_rep I s z₁
    obtain ⟨a₂, d₂, hz₂⟩ := locNormalSection_rep I s z₂
    have hmul : (z₁ * z₂).1 =
        loc (a₁.1 * a₂.1) * IsLocalization.Away.invSelf s ^ (d₁ + d₂) := by
      change z₁.1 * z₂.1 = _
      rw [hz₁, hz₂, map_mul, pow_add]
      ring
    change toFun (z₁ * z₂) = 0
    rw [hval (z₁ * z₂) (a₁ * a₂) (d₁ + d₂) hmul]
    rw [(Ideal.toCotangent_eq_zero _ _).mpr (by
      rw [pow_two]; exact Ideal.mul_mem_mul a₁.2 a₂.2), map_zero, map_zero, zero_mul]
  let g : I_loc.Cotangent →ₗ[Localization.Away s] B_loc := Ideal.Cotangent.lift f hf_mul
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a z => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact g.map_smul r z }

@[simp]
lemma locNormalSection_apply_toCotangent {R : Type u} [CommRing R] {I : Ideal R}
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (s : R) (a : I) :
    locNormalSection ξ s
        ((I.map (algebraMap R (Localization.Away s))).toCotangent
          ⟨algebraMap R (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩) =
      Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (algebraMap R (Localization.Away s)))
        (fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hx)
        (ξ (I.toCotangent a)) := by
  let z : I.map (algebraMap R (Localization.Away s)) :=
    ⟨algebraMap R (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩
  have h1 := locNormalSection_wd ξ s
    (locNormalSection_rep I s z).choose a
    (locNormalSection_rep I s z).choose_spec.choose 0
    ((locNormalSection_rep I s z).choose_spec.choose_spec.symm.trans (by simp [z]))
  simpa [locNormalSection] using h1

lemma locNormalSection_eq_of_eq {R : Type u} [CommRing R] {I : Ideal R}
    (ξ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) {s₁ s₂ : R} (hs : s₁ = s₂)
    (e : Localization.Away s₁ ≃+* Localization.Away s₂)
    (he : ∀ x : R, e (algebraMap R _ x) = algebraMap R _ x) :
    equivNormalSection e (by
      rw [Ideal.map_map]
      congr 1
      ext x
      exact he x) (locNormalSection ξ s₁) = locNormalSection ξ s₂ := by
  subst hs
  have he_id : e = RingEquiv.refl (Localization.Away s₁) := by
    ext z
    obtain ⟨⟨p, ⟨_, d, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s₁) z
    dsimp only at hz
    have h1 := congrArg e hz
    rw [map_mul, he, he] at h1
    have h2 : e z * algebraMap R _ (s₁ ^ d) = z * algebraMap R _ (s₁ ^ d) :=
      h1.trans hz.symm
    have h3 := congrArg (· * IsLocalization.Away.invSelf s₁ ^ d) h2
    rw [mul_assoc, mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf s₁,
      one_pow, mul_one, mul_one] at h3
    exact h3
  subst he_id
  ext z
  let I_loc := I.map (algebraMap R (Localization.Away s₁))
  obtain ⟨⟨y, hy⟩, rfl⟩ := I_loc.toCotangent_surjective z
  have h := equivNormalSection_apply_toCotangent (I := I_loc) (J := I_loc)
    (RingEquiv.refl _) (Ideal.map_id I_loc) (locNormalSection ξ s₁) ⟨y, hy⟩
  rw [quotientEquiv_refl_apply] at h
  exact h

@[simp]
lemma locNormalSection_add {R : Type u} [CommRing R] {I : Ideal R}
    (ξ₁ ξ₂ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (s : R) :
    locNormalSection (ξ₁ + ξ₂) s = locNormalSection ξ₁ s + locNormalSection ξ₂ s := by
  let loc : R →+* Localization.Away s := algebraMap R (Localization.Away s)
  let I_loc : Ideal (Localization.Away s) := I.map loc
  ext z
  obtain ⟨⟨y, hy⟩, rfl⟩ := I_loc.toCotangent_surjective z
  refine Submodule.span_induction (p := fun w (hw : w ∈ I_loc) =>
      locNormalSection (ξ₁ + ξ₂) s (I_loc.toCotangent ⟨w, hw⟩) =
        (locNormalSection ξ₁ s + locNormalSection ξ₂ s) (I_loc.toCotangent ⟨w, hw⟩))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, ha, rfl⟩
    rw [LinearMap.add_apply, locNormalSection_apply_toCotangent (ξ₁ + ξ₂) s ⟨a, ha⟩,
      locNormalSection_apply_toCotangent ξ₁ s ⟨a, ha⟩,
      locNormalSection_apply_toCotangent ξ₂ s ⟨a, ha⟩, LinearMap.add_apply, map_add]
  · change locNormalSection (ξ₁ + ξ₂) s (I_loc.toCotangent 0) =
      (locNormalSection ξ₁ s + locNormalSection ξ₂ s) (I_loc.toCotangent 0)
    simp
  · intro w₁ w₂ hw₁ hw₂ h₁ h₂
    have hsub : (⟨w₁ + w₂, add_mem hw₁ hw₂⟩ : I_loc) =
        ⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩ := rfl
    rw [hsub, map_add, map_add, map_add, h₁, h₂]
  · intro c w hw h
    have hsub : (⟨c • w, Submodule.smul_mem I_loc c hw⟩ : I_loc) = c • ⟨w, hw⟩ := rfl
    rw [hsub, map_smul, ← algebraMap_smul (Localization.Away s ⧸ I_loc) c,
      LinearMap.map_smul, LinearMap.map_smul, h]

@[simp]
lemma locNormalSection_zero {R : Type u} [CommRing R] {I : Ideal R} (s : R) :
    locNormalSection (0 : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) s = 0 := by
  have h := locNormalSection_add (0 : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) 0 s
  rw [add_zero] at h
  exact left_eq_add.mp h

@[simp]
lemma locNormalSection_sub {R : Type u} [CommRing R] {I : Ideal R}
    (ξ₁ ξ₂ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I) (s : R) :
    locNormalSection (ξ₁ - ξ₂) s = locNormalSection ξ₁ s - locNormalSection ξ₂ s := by
  apply eq_sub_of_add_eq
  rw [← locNormalSection_add, sub_add_cancel]

end NormalTransport

/-! ### Section 2: Overlap Predicates and Projection Compatibility -/

section OverlapPredicates

variable {k : Type u} [Field k] {r : ℕ} [NeZero r]

/-- Two normal sections `(ξ₀, ξ₁)` on charts `U₀, U₁` glue on `Localization.Away (X 0)`
via `projChartOverlapEquiv k r`. -/
def NormalPairGlued (I₀ I₁ : Ideal (MvPolynomial (Fin r) k))
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀)
    (ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁]
      MvPolynomial (Fin r) k ⧸ I₁) : Prop :=
  equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hglue
      (locNormalSection ξ₀ (MvPolynomial.X (0 : Fin r))) =
    locNormalSection ξ₁ (MvPolynomial.X (0 : Fin r))

/-- Two-chart Čech surjectivity for the normal bundle on `U₀, U₁`: every normal section `δ` on
the overlap `U₀ ⊓ U₁` is a difference `e_ov(η₀|_{U₀∩U₁}) - η₁|_{U₀∩U₁}`. -/
def TwoChartNormalCechSurj (I₀ I₁ : Ideal (MvPolynomial (Fin r) k))
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))) : Prop :=
  ∀ δ : (I₁.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).Cotangent
      →ₗ[Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) ⧸
        I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))]
      (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) ⧸
        I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))),
    ∃ (η₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀]
        MvPolynomial (Fin r) k ⧸ I₀)
      (η₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁]
        MvPolynomial (Fin r) k ⧸ I₁),
      equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hglue
          (locNormalSection η₀ (MvPolynomial.X (0 : Fin r))) -
        locNormalSection η₁ (MvPolynomial.X (0 : Fin r)) = δ

end OverlapPredicates

section OverlapCompatibility

/-- Transport a `Localization.Away` `k`-algebra along an equality of the inverted element in
`PolyArtin k r n`. -/
def polyArtinLocCast (k : Type u) [Field k] (r n : ℕ)
    {a b : PolyArtin k r n} (h : a = b) :
    Localization.Away a ≃ₐ[k] Localization.Away b := by
  subst h
  exact AlgEquiv.refl

@[simp]
lemma polyArtinLocCast_algebraMap (k : Type u) [Field k] (r n : ℕ)
    {a b : PolyArtin k r n} (h : a = b) (p : PolyArtin k r n) :
    polyArtinLocCast k r n h (algebraMap _ _ p) = algebraMap _ _ p := by
  subst h
  rfl

/-- Canonical identification between `((polyArtinStep k r n).away (X 0)).Qₙ` and
`Localization.Away (X 0 : PolyArtin k r n)`. -/
def polyArtinAwayProjEquiv (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away ((polyArtinStep k r n).proj (MvPolynomial.X (0 : Fin r))) ≃ₐ[k]
      Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n) :=
  polyArtinLocCast k r n (polyArtinProj_X k r n 0)

lemma polyArtinAwayProjEquiv_algebraMap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (p : PolyArtin k r n) :
    polyArtinAwayProjEquiv k r n (algebraMap _ _ p) = algebraMap _ _ p :=
  polyArtinLocCast_algebraMap k r n (polyArtinProj_X k r n 0) p

/-- Overlap involution on `((polyArtinStep k r n).away (X 0)).Qₙ` matching
`projChartOverlapEquiv (ArtinRing k n) r`. -/
def polyArtinOverlapProjEquiv (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away ((polyArtinStep k r n).proj (MvPolynomial.X (0 : Fin r))) ≃+*
      Localization.Away ((polyArtinStep k r n).proj (MvPolynomial.X (0 : Fin r))) :=
  ((polyArtinAwayProjEquiv k r n).toRingEquiv.trans
    (projChartOverlapEquiv (ArtinRing k n) r).toRingEquiv).trans
    (polyArtinAwayProjEquiv k r n).symm.toRingEquiv

/-- Compatibility of `projChartOverlapEquiv` with `awayProj` on
`(polyArtinStep k r n).away (X 0)`. -/
lemma projChartOverlapEquiv_awayProj (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) :
    (polyArtinStep k r n).awayProj (MvPolynomial.X 0)
        (projChartOverlapEquiv (ArtinRing k (n + 1)) r z) =
      polyArtinOverlapProjEquiv k r n ((polyArtinStep k r n).awayProj (MvPolynomial.X 0) z) := by
  let S := polyArtinStep k r n
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  let xₙ : PolyArtin k r n := MvPolynomial.X 0
  let f : ArtinRing k (n + 1) →+* ArtinRing k n := (artinProj k n).toRingHom
  have hsub : Submonoid.powers x₁ ≤ (Submonoid.powers xₙ).comap (MvPolynomial.map f) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [x₁, xₙ]⟩
  have hpr : S.proj = MvPolynomial.map f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.map_C]
      exact polyArtinProj_C k r n a
    · intro i
      rw [MvPolynomial.map_X]
      exact polyArtinProj_X k r n i
  let φ : Localization.Away x₁ →+* Localization.Away xₙ :=
    (polyArtinAwayProjEquiv k r n).toRingHom.comp (S.awayProj x₁)
  have hφ_eq : φ = IsLocalization.map (Localization.Away xₙ) (MvPolynomial.map f) hsub := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x₁)
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      S.awayProj_algebraMap, IsLocalization.map_eq hsub p]
    exact (polyArtinAwayProjEquiv_algebraMap k r n (S.proj p)).trans
      (congrArg (algebraMap (PolyArtin k r n) (Localization.Away xₙ))
        (RingHom.congr_fun hpr p))
  apply (polyArtinAwayProjEquiv k r n).injective
  have hL : polyArtinAwayProjEquiv k r n
      (S.awayProj x₁ (projChartOverlapEquiv (ArtinRing k (n + 1)) r z)) =
      φ (projChartOverlapEquiv (ArtinRing k (n + 1)) r z) := rfl
  have hR : polyArtinAwayProjEquiv k r n
      (polyArtinOverlapProjEquiv k r n (S.awayProj x₁ z)) =
      projChartOverlapEquiv (ArtinRing k n) r (φ z) := by
    simp [polyArtinOverlapProjEquiv, φ]
  rw [hL, hR, hφ_eq]
  exact RingHom.congr_fun (projChartOverlapEquiv_map r f) z

/-- Canonical identification between `((polyArtinStep k r n).away (X 0)).Q₀` and
`Localization.Away (X 0 : MvPolynomial (Fin r) k)`. -/
def polyArtinAwayBaseEquiv (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))) ≃ₐ[k]
      Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) :=
  localizationAwayCast (R := k) (polyToBase_X k r (n + 1) 0)

lemma polyArtinAwayBaseEquiv_algebraMap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (p : MvPolynomial (Fin r) k) :
    polyArtinAwayBaseEquiv k r n (algebraMap _ _ p) = algebraMap _ _ p :=
  localizationAwayCast_algebraMap k (polyToBase_X k r (n + 1) 0) p

lemma polyArtinAwayBaseEquiv_symm_algebraMap (k : Type u) [Field k] (r n : ℕ)
    [NeZero r] (p : MvPolynomial (Fin r) k) :
    (polyArtinAwayBaseEquiv k r n).symm (algebraMap _ _ p) = algebraMap _ _ p :=
  (polyArtinAwayBaseEquiv k r n).injective
    (by rw [AlgEquiv.apply_symm_apply, polyArtinAwayBaseEquiv_algebraMap])

/-- Overlap involution on `((polyArtinStep k r n).away (X 0)).Q₀` matching
`projChartOverlapEquiv k r`. -/
def polyArtinOverlapBaseEquiv (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))) ≃ₐ[k]
      Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))) :=
  ((polyArtinAwayBaseEquiv k r n).trans (projChartOverlapEquiv k r)).trans
    (polyArtinAwayBaseEquiv k r n).symm

@[simp] lemma polyArtinOverlapBaseEquiv_symm (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    (polyArtinOverlapBaseEquiv k r n).symm = polyArtinOverlapBaseEquiv k r n := by
  ext z; simp [polyArtinOverlapBaseEquiv]

/-- Compatibility of `projChartOverlapEquiv` with `awayToBase` on
`(polyArtinStep k r n).away (X 0)`. -/
lemma projChartOverlapEquiv_awayToBase {k : Type u} [Field k] (r n : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) :
    (polyArtinStep k r n).awayToBase (MvPolynomial.X 0)
        (projChartOverlapEquiv (ArtinRing k (n + 1)) r z) =
      polyArtinOverlapBaseEquiv k r n ((polyArtinStep k r n).awayToBase (MvPolynomial.X 0) z) := by
  let S := polyArtinStep k r n
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let f : ArtinRing k (n + 1) →+* k := (artinToField k (n + 1)).toRingHom
  have hsub : Submonoid.powers x₁ ≤ (Submonoid.powers x₀).comap (MvPolynomial.map f) :=
    fun _ ⟨m, hm⟩ => ⟨m, by subst hm; simp [x₁, x₀]⟩
  let φ : Localization.Away x₁ →+* Localization.Away x₀ :=
    IsLocalization.map (Localization.Away x₀) (MvPolynomial.map f) hsub
  have hφ_eq : (polyArtinAwayBaseEquiv k r n).toRingHom.comp (S.awayToBase x₁) = φ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers x₁) (RingHom.ext fun p => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, S.awayToBase_algebraMap,
      IsLocalization.map_eq hsub p]
    exact polyArtinAwayBaseEquiv_algebraMap k r n (S.toBase p)
  apply (polyArtinAwayBaseEquiv k r n).injective
  have hz : polyArtinAwayBaseEquiv k r n (S.awayToBase x₁ z) = φ z := RingHom.congr_fun hφ_eq z
  rw [show polyArtinAwayBaseEquiv k r n
      (S.awayToBase x₁ (projChartOverlapEquiv (ArtinRing k (n + 1)) r z)) =
      φ (projChartOverlapEquiv (ArtinRing k (n + 1)) r z) from RingHom.congr_fun hφ_eq _,
    show polyArtinAwayBaseEquiv k r n (polyArtinOverlapBaseEquiv k r n (S.awayToBase x₁ z)) =
      projChartOverlapEquiv k r (φ z) by simp [polyArtinOverlapBaseEquiv, hz]]
  exact RingHom.congr_fun (projChartOverlapEquiv_map r f) z

/-- Compatibility of `projChartOverlapEquiv` with `awayMulTop` on
`(polyArtinStep k r n).away (X 0)`. -/
lemma projChartOverlapEquiv_awayMulTop {k : Type u} [Field k] (r n : ℕ) [NeZero r]
    (u : Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))) :
    projChartOverlapEquiv (ArtinRing k (n + 1)) r
        ((polyArtinStep k r n).awayMulTop (MvPolynomial.X 0) u) =
      (polyArtinStep k r n).awayMulTop (MvPolynomial.X 0)
        (polyArtinOverlapBaseEquiv k r n u) := by
  let S := polyArtinStep k r n
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let f : k →+* ArtinRing k (n + 1) := algebraMap k (ArtinRing k (n + 1))
  let c : ArtinRing k (n + 1) := artinT k (n + 1) ^ (n + 1)
  have hsub : Submonoid.powers x₀ ≤ (Submonoid.powers x₁).comap (MvPolynomial.map f) :=
    fun _ ⟨m, hm⟩ => ⟨m, by subst hm; simp [x₀, x₁]⟩
  let ψ : Localization.Away x₀ →+* Localization.Away x₁ :=
    IsLocalization.map (Localization.Away x₁) (MvPolynomial.map f) hsub
  have hmt : ∀ v, S.awayMulTop x₁ v =
      algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (MvPolynomial.C c) *
        ψ (polyArtinAwayBaseEquiv k r n v) := fun v => by
    refine Localization.induction_on v fun a => ?_
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow (S.toBase x₁) a.1 d :=
      congrArg (Localization.mk a.1) (Subtype.ext (by simpa using hd.symm))
    have hunit : IsUnit (algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (x₁ ^ d)) := by
      simpa [map_pow] using (IsLocalization.Away.algebraMap_isUnit x₁).pow d
    apply hunit.mul_right_cancel
    have hψd : ψ (algebraMap _ _ (x₀ ^ d)) = algebraMap _ _ (x₁ ^ d) := by
      rw [IsLocalization.map_eq hsub, map_pow, MvPolynomial.map_X]
    have hed : polyArtinAwayBaseEquiv k r n (algebraMap _ _ (S.toBase x₁ ^ d)) =
        algebraMap _ _ (x₀ ^ d) := by
      rw [polyArtinAwayBaseEquiv_algebraMap, show S.toBase x₁ = x₀ from polyToBase_X k r (n + 1) 0]
    rw [ha, S.awayMulTop_mk, locMkPow_mul_algebraMap_pow, mul_assoc, ← hψd, ← map_mul,
      ← hed, ← map_mul, locMkPow_mul_algebraMap_pow, polyArtinAwayBaseEquiv_algebraMap,
      IsLocalization.map_eq hsub, ← map_mul]
    exact congrArg (algebraMap _ _) (polyMulTop_def k r n a.1)
  rw [hmt u, projChartOverlapEquiv_C_mul_map r f c hsub, hmt (polyArtinOverlapBaseEquiv k r n u)]
  congr 2; simp [polyArtinOverlapBaseEquiv]

/-- Overlap gluing of base ideals transported to `Localization.Away (S.toBase (X 0))`. -/
lemma overlap_glue_awayBase (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))) :
    (I₀.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))))).map
      (polyArtinOverlapBaseEquiv k r n).toRingHom =
    I₁.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))))) := by
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let s₀ := (polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))
  have hmap_base : ∀ I : Ideal (MvPolynomial (Fin r) k),
      (I.map (algebraMap _ (Localization.Away s₀))).map
        (polyArtinAwayBaseEquiv k r n).toRingHom =
      I.map (algebraMap _ (Localization.Away x₀)) := by
    intro I
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_algebraMap k r n p
  have hmap_symm : ∀ I : Ideal (MvPolynomial (Fin r) k),
      (I.map (algebraMap _ (Localization.Away x₀))).map
        (polyArtinAwayBaseEquiv k r n).symm.toRingHom =
      I.map (algebraMap _ (Localization.Away s₀)) := by
    intro I
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_symm_algebraMap k r n p
  have hcomp : (polyArtinOverlapBaseEquiv k r n).toRingHom =
      (polyArtinAwayBaseEquiv k r n).symm.toRingHom.comp
        ((projChartOverlapEquiv k r).toRingHom.comp
          (polyArtinAwayBaseEquiv k r n).toRingHom) := rfl
  rw [hcomp, ← Ideal.map_map, ← Ideal.map_map, hmap_base I₀, hglue, hmap_symm I₁]

end OverlapCompatibility

/-! ### Section 3: Base Steps (Orders 0 and 1) and Inductive Step (`n → n + 1`) -/

section InductiveLifting

variable {k : Type u} [Field k] {r : ℕ} [NeZero r]

/-- At order `0`, the base chains `FlatLiftChain.base I₀` and `FlatLiftChain.base I₁` glue on
`Localization.Away (X 0)` via `projChartOverlapEquiv (ArtinRing k 0) r`. -/
lemma base_chain_glued {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))) :
    (((FlatLiftChain.base I₀).ideal 0).map (algebraMap (PolyArtin k r 0)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 0)))).map
      (projChartOverlapEquiv (ArtinRing k 0) r).toRingHom =
    ((FlatLiftChain.base I₁).ideal 0).map (algebraMap (PolyArtin k r 0)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 0))) := by
  let f : k →+* ArtinRing k 0 := (artinZeroEquiv k).symm.toRingHom
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let xA : PolyArtin k r 0 := MvPolynomial.X 0
  have hsub : Submonoid.powers x₀ ≤ (Submonoid.powers xA).comap (MvPolynomial.map f) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [x₀, xA]⟩
  let φ : Localization.Away x₀ →+* Localization.Away xA :=
    IsLocalization.map (Localization.Away xA) (MvPolynomial.map f) hsub
  have hbase_eq : ∀ I : Ideal (MvPolynomial (Fin r) k),
      ((FlatLiftChain.base I).ideal 0).map (algebraMap (PolyArtin k r 0) (Localization.Away xA)) =
        (I.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away x₀))).map φ := fun I => by
    rw [FlatLiftChain.base_ideal_zero, Ideal.map_map, Ideal.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq hsub,
        MvPolynomial.map_C]
      congr 1
      exact polyArtinZeroEquiv_symm_C k r c
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq hsub,
        MvPolynomial.map_X]
      congr 1
      exact polyArtinZeroEquiv_symm_X k r i
  rw [hbase_eq I₀, hbase_eq I₁, Ideal.map_map, ← projChartOverlapEquiv_map r f,
    ← Ideal.map_map, hglue]

/-- The trivial first-order lifts glue on `Localization.Away (X 0)` via
`projChartOverlapEquiv (ArtinRing k 1) r`. -/
lemma trivialFirstOrderLift_glued {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))) :
    ((trivialFirstOrderLift I₀).map (algebraMap (PolyArtin k r 1)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 1)))).map
      (projChartOverlapEquiv (ArtinRing k 1) r).toRingHom =
    (trivialFirstOrderLift I₁).map (algebraMap (PolyArtin k r 1)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 1))) := by
  let f : k →+* ArtinRing k 1 := algebraMap k (ArtinRing k 1)
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let x₁ : PolyArtin k r 1 := MvPolynomial.X 0
  have hsub : Submonoid.powers x₀ ≤ (Submonoid.powers x₁).comap (MvPolynomial.map f) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [x₀, x₁]⟩
  let φ : Localization.Away x₀ →+* Localization.Away x₁ :=
    IsLocalization.map (Localization.Away x₁) (MvPolynomial.map f) hsub
  have htriv_eq : ∀ I : Ideal (MvPolynomial (Fin r) k),
      (trivialFirstOrderLift I).map (algebraMap (PolyArtin k r 1) (Localization.Away x₁)) =
        (I.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away x₀))).map φ := fun I => by
    rw [trivialFirstOrderLift_def, Ideal.map_map, Ideal.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq hsub,
        MvPolynomial.map_C]
      congr 1
      exact polyLiftBase_C k r 1 c
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq hsub,
        MvPolynomial.map_X]
      congr 1
      exact polyLiftBase_X k r 1 i
  rw [htriv_eq I₀, htriv_eq I₁, Ideal.map_map, ← projChartOverlapEquiv_map r f,
    ← Ideal.map_map, hglue]

private lemma polyArtinOverlapBaseEquiv_apply_eq (n : ℕ)
    (x : Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))) :
    (polyArtinOverlapBaseEquiv k r n).toRingEquiv x =
      (((polyArtinAwayBaseEquiv k r n).toRingEquiv.trans
          (projChartOverlapEquiv k r).toRingEquiv).trans
        (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv) x := by
  rw [AlgEquiv.coe_toRingEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv]
  rfl

private lemma torsorAct_equivNormalSection_congr {S' : ArtinRingStep.{u}}
    {I_a I_b : Ideal S'.Q₀} (e : S'.Q₀ ≃+* S'.Q₀)
    (hI : I_a.map e.toRingHom = I_b) (ζ : I_a.Cotangent →ₗ[S'.Q₀ ⧸ I_a] S'.Q₀ ⧸ I_a)
    (J : Ideal S'.Q₁) :
    S'.torsorAct (I_a.map e.toRingHom) (equivNormalSection e rfl ζ) J =
      S'.torsorAct I_b (equivNormalSection e hI ζ) J := by
  subst hI
  rfl

private lemma equivNormalSection_polyArtinOverlapBaseEquiv (n : ℕ)
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀)
    (hmap_symm :
      (I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (polyArtinAwayBaseEquiv k r n).symm.toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))))) :
    equivNormalSection (polyArtinOverlapBaseEquiv k r n).toRingEquiv
        (overlap_glue_awayBase k r n hglue)
        (locNormalSection ξ₀ ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))) =
      equivNormalSection (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv hmap_symm
        (equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hglue
          (locNormalSection ξ₀ (MvPolynomial.X (0 : Fin r)))) := by
  let S := polyArtinStep k r n
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  have hmap_base :
      (I₀.map (algebraMap _ (Localization.Away (S.toBase x₁)))).map
        (polyArtinAwayBaseEquiv k r n).toRingHom =
      I₀.map (algebraMap _ (Localization.Away x₀)) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_algebraMap k r n p
  have hloc₀ :
      equivNormalSection (polyArtinAwayBaseEquiv k r n).toRingEquiv hmap_base
          (locNormalSection ξ₀ (S.toBase x₁)) =
        locNormalSection ξ₀ x₀ :=
    locNormalSection_eq_of_eq ξ₀ (polyToBase_X k r (n + 1) 0)
      (polyArtinAwayBaseEquiv k r n).toRingEquiv (polyArtinAwayBaseEquiv_algebraMap k r n)
  rw [← hloc₀, equivNormalSection_trans, equivNormalSection_trans]
  exact equivNormalSection_congr_equiv (polyArtinOverlapBaseEquiv_apply_eq n) _ _ _

private lemma torsorAct_away_map_equiv {S : ArtinRingStep.{u}} (s : S.Q₁)
    (e₀ : Localization.Away (S.toBase s) ≃+* Localization.Away (S.toBase s))
    (e₁ : Localization.Away s ≃+* Localization.Away s)
    (hbase : ∀ z, (S.away s).toBase (e₁ z) = e₀ ((S.away s).toBase z))
    (hmul : ∀ u, e₁ ((S.away s).mulTop u) = (S.away s).mulTop (e₀ u))
    {I₀ I₁ : Ideal S.Q₀} {Jₙ : Ideal S.Qₙ} {J₁ : Ideal S.Q₁}
    (hglue_base : (I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s)))).map e₀.toRingHom =
      I₁.map (algebraMap S.Q₀ (Localization.Away (S.toBase s))))
    (hflat : S.IsFlatLift I₀ Jₙ J₁)
    (ξ₀ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀) :
    ((S.torsorAct I₀ ξ₀ J₁).map (algebraMap S.Q₁ (Localization.Away s))).map e₁.toRingHom =
      (S.away s).torsorAct (I₁.map (algebraMap S.Q₀ (Localization.Away (S.toBase s))))
        (equivNormalSection e₀ hglue_base (locNormalSection ξ₀ (S.toBase s)))
        ((J₁.map (algebraMap S.Q₁ (Localization.Away s))).map e₁.toRingHom) := by
  have haway₀ := S.torsorAct_map_away s hflat ξ₀ (locNormalSection ξ₀ (S.toBase s))
    (fun a => locNormalSection_apply_toCotangent ξ₀ (S.toBase s) a)
  have heq_equiv := ArtinRingStep.torsorAct_map_equiv
    (S := S.away s) (S' := S.away s) e₀ e₁ hbase hmul
    (S.isFlatLift_away s hflat)
    (locNormalSection ξ₀ (S.toBase s))
    (equivNormalSection e₀ rfl (locNormalSection ξ₀ (S.toBase s)))
    (fun a => equivNormalSection_apply_toCotangent e₀ rfl
      (locNormalSection ξ₀ (S.toBase s)) a)
  rw [haway₀, heq_equiv]
  exact torsorAct_equivNormalSection_congr (S' := S.away s) e₀ hglue_base
    (locNormalSection ξ₀ (S.toBase s))
    ((J₁.map (algebraMap S.Q₁ (Localization.Away s))).map e₁.toRingHom)

private lemma torsorAct_polyArtin_overlap_map (n : ℕ)
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {Jₙ : Ideal (PolyArtin k r n)} {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I₀ Jₙ J₁)
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀) :
    (((polyArtinStep k r n).torsorAct I₀ ξ₀ J₁).map (algebraMap (PolyArtin k r (n + 1))
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))))).map
      (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingHom =
    ((polyArtinStep k r n).away (MvPolynomial.X 0)).torsorAct
      (I₁.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r))))))
      (equivNormalSection (polyArtinOverlapBaseEquiv k r n).toRingEquiv
        (overlap_glue_awayBase k r n hglue)
        (locNormalSection ξ₀ ((polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)))))
      ((J₁.map (algebraMap (PolyArtin k r (n + 1))
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))))).map
        (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingHom) := by
  let S := polyArtinStep k r n
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  let e₀ := (polyArtinOverlapBaseEquiv k r n).toRingEquiv
  let e₁ := (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingEquiv
  have he₁_hom : (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingHom = e₁.toRingHom :=
    RingHom.ext fun z => by
      change (projChartOverlapEquiv (ArtinRing k (n + 1)) r) z = e₁ z
      exact (congrFun (AlgEquiv.coe_toRingEquiv _) z).symm
  rw [he₁_hom]
  exact torsorAct_away_map_equiv (S := S) x₁ e₀ e₁
    (fun z => by
      change S.awayToBase x₁ (e₁ z) = e₀ (S.awayToBase x₁ z)
      simpa only [e₀, e₁, AlgEquiv.coe_toRingEquiv] using projChartOverlapEquiv_awayToBase r n z)
    (fun u => by
      change e₁ (S.awayMulTop x₁ u) = S.awayMulTop x₁ (e₀ u)
      simpa only [e₀, e₁, AlgEquiv.coe_toRingEquiv] using projChartOverlapEquiv_awayMulTop r n u)
    (overlap_glue_awayBase k r n hglue) hflat ξ₀

/-- At order `1`, if `(ξ₀, ξ₁)` satisfies `NormalPairGlued`, then `firstOrderLift I₀ ξ₀`
and `firstOrderLift I₁ ξ₁` glue on `Localization.Away (X 0)`. -/
lemma firstOrderLift_glued {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀)
    (ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁)
    (hξ : NormalPairGlued I₀ I₁ hglue ξ₀ ξ₁) :
    ((firstOrderLift I₀ ξ₀).map (algebraMap (PolyArtin k r 1)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 1)))).map
      (projChartOverlapEquiv (ArtinRing k 1) r).toRingHom =
    (firstOrderLift I₁ ξ₁).map (algebraMap (PolyArtin k r 1)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r 1))) := by
  let S := polyArtinStep k r 0
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let x₁ : PolyArtin k r 1 := MvPolynomial.X 0
  let C₀ : FlatLiftChain I₀ 1 :=
    (FlatLiftChain.base I₀).extend (trivialFirstOrderLift I₀)
      (trivialFirstOrderLift_isFlatLiftStep I₀)
  let C₁ : FlatLiftChain I₁ 1 :=
    (FlatLiftChain.base I₁).extend (trivialFirstOrderLift I₁)
      (trivialFirstOrderLift_isFlatLiftStep I₁)
  have hflat₀ :
      S.IsFlatLift I₀ ((FlatLiftChain.base I₀).ideal 0) (trivialFirstOrderLift I₀) :=
    C₀.isFlatLift
  have hflat₁ :
      S.IsFlatLift I₁ ((FlatLiftChain.base I₁).ideal 0) (trivialFirstOrderLift I₁) :=
    C₁.isFlatLift
  have hmap_symm :
      (I₁.map (algebraMap _ (Localization.Away x₀))).map
        (polyArtinAwayBaseEquiv k r 0).symm.toRingHom =
      I₁.map (algebraMap _ (Localization.Away (S.toBase x₁))) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_symm_algebraMap k r 0 p
  have hloc₁ :
      equivNormalSection (polyArtinAwayBaseEquiv k r 0).symm.toRingEquiv hmap_symm
          (locNormalSection ξ₁ x₀) =
        locNormalSection ξ₁ (S.toBase x₁) :=
    locNormalSection_eq_of_eq ξ₁ (polyToBase_X k r 1 0).symm
      (polyArtinAwayBaseEquiv k r 0).symm.toRingEquiv
      (polyArtinAwayBaseEquiv_symm_algebraMap k r 0)
  have hξ_base :
      equivNormalSection (polyArtinOverlapBaseEquiv k r 0).toRingEquiv
          (overlap_glue_awayBase k r 0 hglue) (locNormalSection ξ₀ (S.toBase x₁)) =
        locNormalSection ξ₁ (S.toBase x₁) := by
    rw [equivNormalSection_polyArtinOverlapBaseEquiv 0 hglue ξ₀ hmap_symm, hξ, hloc₁]
  have haway₁ := S.torsorAct_map_away x₁ hflat₁ ξ₁ (locNormalSection ξ₁ (S.toBase x₁))
    (fun a => locNormalSection_apply_toCotangent ξ₁ (S.toBase x₁) a)
  rw [firstOrderLift_def, firstOrderLift_def,
    torsorAct_polyArtin_overlap_map 0 hglue hflat₀ ξ₀,
    haway₁, hξ_base, trivialFirstOrderLift_glued hglue]

/-- **Inductive glued lifting step (`n → n + 1`)**: given glued `FlatLiftChain`s `(C₀, C₁)`
of length `n` for locally regular ideals `(I₀, I₁)` with `TwoChartNormalCechSurj`, there
exist flat lifts `(J₀, J₁)` at level `n + 1` that glue on `Localization.Away (X 0)`. -/
theorem exists_glued_flatLift_succ
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hreg₀ : IsLocallyRegularIdeal I₀) (hreg₁ : IsLocallyRegularIdeal I₁)
    (hcech : TwoChartNormalCechSurj I₀ I₁ hglue)
    {n : ℕ} (C₀ : FlatLiftChain I₀ n) (C₁ : FlatLiftChain I₁ n)
    (hglue_n :
      ((C₀.ideal (Fin.last n)).map (algebraMap (PolyArtin k r n)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))).map
        (projChartOverlapEquiv (ArtinRing k n) r).toRingHom =
      (C₁.ideal (Fin.last n)).map (algebraMap (PolyArtin k r n)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))) :
    ∃ (J₀ J₁ : Ideal (PolyArtin k r (n + 1))),
      IsFlatLiftStep I₀ n (C₀.ideal (Fin.last n)) J₀ ∧
      IsFlatLiftStep I₁ n (C₁.ideal (Fin.last n)) J₁ ∧
      (J₀.map (algebraMap (PolyArtin k r (n + 1))
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))))).map
        (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingHom =
      J₁.map (algebraMap (PolyArtin k r (n + 1))
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))) := by
  -- Step 1: Lift each chart independently via `AffineLciLift.exists_flatLift_succ`.
  obtain ⟨J₀', hstep₀'⟩ := exists_flatLift_succ hreg₀ C₀
  obtain ⟨J₁', hstep₁'⟩ := exists_flatLift_succ hreg₁ C₁
  let S := polyArtinStep k r n
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let xₙ : PolyArtin k r n := MvPolynomial.X 0
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  let loc₁ := algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁)
  let e₁ := (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingEquiv
  let e₀ := (polyArtinOverlapBaseEquiv k r n).toRingEquiv
  let I₀_loc' := I₀.map (algebraMap _ (Localization.Away (S.toBase x₁)))
  let I₁_loc' := I₁.map (algebraMap _ (Localization.Away (S.toBase x₁)))
  let Iₙ₀_loc' := (C₀.ideal (Fin.last n)).map
    (algebraMap (PolyArtin k r n) (Localization.Away (S.proj x₁)))
  let Iₙ₁_loc' := (C₁.ideal (Fin.last n)).map
    (algebraMap (PolyArtin k r n) (Localization.Away (S.proj x₁)))
  have hglue_base : I₀_loc'.map e₀.toRingHom = I₁_loc' :=
    overlap_glue_awayBase k r n hglue
  have hglue_proj :
      Iₙ₀_loc'.map (polyArtinOverlapProjEquiv k r n).toRingHom = Iₙ₁_loc' := by
    have hm : ∀ J : Ideal (PolyArtin k r n),
        (J.map (algebraMap _ (Localization.Away (S.proj x₁)))).map
          (polyArtinAwayProjEquiv k r n).toRingHom =
        J.map (algebraMap _ (Localization.Away xₙ)) := by
      intro J
      rw [Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro p
      exact polyArtinAwayProjEquiv_algebraMap k r n p
    have hm_symm : ∀ J : Ideal (PolyArtin k r n),
        (J.map (algebraMap _ (Localization.Away xₙ))).map
          (polyArtinAwayProjEquiv k r n).symm.toRingHom =
        J.map (algebraMap _ (Localization.Away (S.proj x₁))) := by
      intro J
      rw [Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro p
      apply (polyArtinAwayProjEquiv k r n).injective
      change polyArtinAwayProjEquiv k r n
          ((polyArtinAwayProjEquiv k r n).symm (algebraMap _ _ p)) =
        polyArtinAwayProjEquiv k r n (algebraMap _ _ p)
      rw [AlgEquiv.apply_symm_apply, polyArtinAwayProjEquiv_algebraMap]
    have hcomp : (polyArtinOverlapProjEquiv k r n).toRingHom =
        (polyArtinAwayProjEquiv k r n).symm.toRingHom.comp
          ((projChartOverlapEquiv (ArtinRing k n) r).toRingHom.comp
            (polyArtinAwayProjEquiv k r n).toRingHom) := rfl
    rw [hcomp, ← Ideal.map_map, ← Ideal.map_map, hm, hglue_n, hm_symm]
  have hflat₀' : S.IsFlatLift I₀ (C₀.ideal (Fin.last n)) J₀' := by
    simpa [FlatLiftChain.extend_ideal_castSucc, FlatLiftChain.extend_ideal_last] using
      (C₀.extend J₀' hstep₀').isFlatLift
  have hflat₁' : S.IsFlatLift I₁ (C₁.ideal (Fin.last n)) J₁' := by
    simpa [FlatLiftChain.extend_ideal_castSucc, FlatLiftChain.extend_ideal_last] using
      (C₁.extend J₁' hstep₁').isFlatLift
  have hflat₀_away := S.isFlatLift_away x₁ hflat₀'
  have hflat₁_away := S.isFlatLift_away x₁ hflat₁'
  -- Step 2: Show `(J₀'.map loc₁).map e₁` is a flat lift of `Iₙ₁_loc'` over `I₁_loc'`.
  let J₀_ov : Ideal (Localization.Away x₁) := (J₀'.map loc₁).map e₁.toRingHom
  let J₁_ov : Ideal (Localization.Away x₁) := J₁'.map loc₁
  have hflat₀_ov : (S.away x₁).IsFlatLift I₁_loc' Iₙ₁_loc' J₀_ov := by
    have he₁_inv : ∀ z, e₁ (e₁ z) = z := fun z => projChartOverlapEquiv_apply_apply _ r z
    have he₀_inv : ∀ v, e₀ (e₀ v) = v := fun v => by
      have h := (polyArtinOverlapBaseEquiv k r n).apply_symm_apply v
      rw [polyArtinOverlapBaseEquiv_symm] at h
      exact h
    have hmem_ov : ∀ z, z ∈ J₀_ov ↔ e₁ z ∈ J₀'.map loc₁ := fun z => by
      rw [Ideal.mem_map_iff_of_surjective e₁.toRingHom e₁.surjective]
      exact ⟨fun ⟨w, hw, hwz⟩ => by
        rw [← hwz]
        change e₁ (e₁ w) ∈ J₀'.map loc₁
        rw [he₁_inv]
        exact hw,
        fun hz => ⟨e₁ z, hz, he₁_inv z⟩⟩
    have hmem_base : ∀ v, v ∈ I₁_loc' ↔ e₀ v ∈ I₀_loc' := fun v => by
      rw [← hglue_base, Ideal.mem_map_iff_of_surjective e₀.toRingHom e₀.surjective]
      exact ⟨fun ⟨w, hw, hwv⟩ => by
        rw [← hwv]
        change e₀ (e₀ w) ∈ I₀_loc'
        rw [he₀_inv]
        exact hw,
        fun hv => ⟨e₀ v, hv, he₀_inv v⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Ideal.map_map]
      have hpr_comp : ((S.away x₁).proj).comp e₁.toRingHom =
          (polyArtinOverlapProjEquiv k r n).toRingHom.comp (S.away x₁).proj := by
        apply RingHom.ext
        intro z
        exact projChartOverlapEquiv_awayProj k r n z
      rw [hpr_comp, ← Ideal.map_map, hflat₀_away.map_proj, hglue_proj]
    · rw [Ideal.map_map]
      have htb_comp : ((S.away x₁).toBase).comp e₁.toRingHom =
          e₀.toRingHom.comp (S.away x₁).toBase := by
        apply RingHom.ext
        intro z
        exact projChartOverlapEquiv_awayToBase r n z
      rw [htb_comp, ← Ideal.map_map, hflat₀_away.map_toBase, hglue_base]
    · intro u
      have hmt := projChartOverlapEquiv_awayMulTop r n u
      change e₁ ((S.away x₁).mulTop u) = (S.away x₁).mulTop (e₀ u) at hmt
      rw [hmem_ov, hmt, hflat₀_away.mulTop_mem_iff, hmem_base]
    · intro g hg
      have he₁_t : e₁ ((S.away x₁).t) = (S.away x₁).t := by
        change projChartOverlapEquiv (ArtinRing k (n + 1)) r
            (algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.C (artinT k (n + 1)))) = _
        rw [projChartOverlapEquiv_algebraMap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          IsScalarTower.algebraMap_apply (ArtinRing k (n + 1)) (PolyArtin k r (n + 1)),
          MvPolynomial.algebraMap_eq]
      have hg' : (S.away x₁).t * e₁ g ∈ J₀'.map loc₁ := by
        have h1 := (hmem_ov _).mp hg
        rwa [map_mul, he₁_t] at h1
      have hpr := hflat₀_away.t_mul_mem (e₁ g) hg'
      have hpr_eq := projChartOverlapEquiv_awayProj k r n g
      change (S.away x₁).proj (e₁ g) =
        polyArtinOverlapProjEquiv k r n ((S.away x₁).proj g) at hpr_eq
      rw [hpr_eq] at hpr
      have hinv_proj : polyArtinOverlapProjEquiv k r n
          (polyArtinOverlapProjEquiv k r n ((S.away x₁).proj g)) = (S.away x₁).proj g := by
        simp [polyArtinOverlapProjEquiv, projChartOverlapEquiv_apply_apply]
      rw [← hglue_proj, ← hinv_proj]
      exact Ideal.mem_map_of_mem (polyArtinOverlapProjEquiv k r n).toRingHom hpr
  -- Step 3: Measure the overlap discrepancy via `existsUnique_torsorAct`.
  obtain ⟨δ', hδ', _⟩ := (S.away x₁).existsUnique_torsorAct hflat₀_ov hflat₁_away
  -- Transport `δ'` to `Localization.Away (X 0 : MvPolynomial (Fin r) k)` and split via `hcech`.
  have hmap_base : ∀ I : Ideal (MvPolynomial (Fin r) k),
      (I.map (algebraMap _ (Localization.Away (S.toBase x₁)))).map
        (polyArtinAwayBaseEquiv k r n).toRingHom =
      I.map (algebraMap _ (Localization.Away x₀)) := by
    intro I
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_algebraMap k r n p
  have hmap_symm : ∀ I : Ideal (MvPolynomial (Fin r) k),
      (I.map (algebraMap _ (Localization.Away x₀))).map
        (polyArtinAwayBaseEquiv k r n).symm.toRingHom =
      I.map (algebraMap _ (Localization.Away (S.toBase x₁))) := by
    intro I
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact polyArtinAwayBaseEquiv_symm_algebraMap k r n p
  let δ := equivNormalSection (polyArtinAwayBaseEquiv k r n).toRingEquiv (hmap_base I₁) δ'
  obtain ⟨η₀, η₁, hη⟩ := hcech δ
  -- Step 4: Adjust `(J₀', J₁')` by `(η₀, η₁)` and verify gluing on the nose.
  let J₀ := S.torsorAct I₀ η₀ J₀'
  let J₁ := S.torsorAct I₁ η₁ J₁'
  have hflat₀ := S.torsorAct_isFlatLift hflat₀' η₀
  have hflat₁ := S.torsorAct_isFlatLift hflat₁' η₁
  refine ⟨J₀, J₁, ⟨hflat₀.map_proj, hflat₀.mulTop_mem_iff⟩,
    ⟨hflat₁.map_proj, hflat₁.mulTop_mem_iff⟩, ?_⟩
  have haway₁ := S.torsorAct_map_away x₁ hflat₁' η₁
    (locNormalSection η₁ (S.toBase x₁))
    (fun a => locNormalSection_apply_toCotangent η₁ (S.toBase x₁) a)
  have hη_base :
      equivNormalSection e₀ hglue_base (locNormalSection η₀ (S.toBase x₁)) =
        locNormalSection η₁ (S.toBase x₁) + δ' := by
    have hloc₁ :
        equivNormalSection (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv (hmap_symm I₁)
            (locNormalSection η₁ x₀) =
          locNormalSection η₁ (S.toBase x₁) :=
      locNormalSection_eq_of_eq η₁ (polyToBase_X k r (n + 1) 0).symm
        (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv
        (polyArtinAwayBaseEquiv_symm_algebraMap k r n)
    have hδ_back :
        equivNormalSection (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv (hmap_symm I₁) δ =
          δ' :=
      equivNormalSection_symm_apply (polyArtinAwayBaseEquiv k r n).toRingEquiv
        (hmap_base I₁) (hmap_symm I₁) δ'
    have hη_add : equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hglue
        (locNormalSection η₀ x₀) = locNormalSection η₁ x₀ + δ := by
      rw [← hη, add_sub_cancel]
    rw [equivNormalSection_polyArtinOverlapBaseEquiv n hglue η₀ (hmap_symm I₁),
      hη_add, equivNormalSection_add, hloc₁, hδ_back]
  have he₁_hom : (projChartOverlapEquiv (ArtinRing k (n + 1)) r).toRingHom = e₁.toRingHom :=
    RingHom.ext fun _ => rfl
  rw [torsorAct_polyArtin_overlap_map n hglue hflat₀' η₀, haway₁, he₁_hom, hη_base,
    (S.away x₁).torsorAct_add hflat₀_ov (locNormalSection η₁ (S.toBase x₁)) δ', hδ']

end InductiveLifting

/-- Complete inductive package: an infinite tower of glued flat chart ideals `(I_{0,n}, I_{1,n})`
lifting `(I₀, I₁)` with first-order lifts `(firstOrderLift I₀ ξ₀, firstOrderLift I₁ ξ₁)`. -/
structure GluedFormalCurveLift {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (I₀ I₁ : Ideal (MvPolynomial (Fin r) k))
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀)
    (ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁]
      MvPolynomial (Fin r) k ⧸ I₁) where
  /-- The chart-0 ideal at order `n`. -/
  ideal₀ : (n : ℕ) → Ideal (PolyArtin k r n)
  /-- The chart-1 ideal at order `n`. -/
  ideal₁ : (n : ℕ) → Ideal (PolyArtin k r n)
  /-- Order-0 chart-0 ideal recovers `I₀`. -/
  base₀ : (ideal₀ 0).map (polyArtinZeroEquiv k r).toRingHom = I₀
  /-- Order-0 chart-1 ideal recovers `I₁`. -/
  base₁ : (ideal₁ 0).map (polyArtinZeroEquiv k r).toRingHom = I₁
  /-- Every chart-0 transition is a flat lift step. -/
  step₀ : ∀ n, IsFlatLiftStep I₀ n (ideal₀ n) (ideal₀ (n + 1))
  /-- Every chart-1 transition is a flat lift step. -/
  step₁ : ∀ n, IsFlatLiftStep I₁ n (ideal₁ n) (ideal₁ (n + 1))
  /-- Order-1 chart-0 ideal is `firstOrderLift I₀ ξ₀`. -/
  first₀ : ideal₀ 1 = firstOrderLift I₀ ξ₀
  /-- Order-1 chart-1 ideal is `firstOrderLift I₁ ξ₁`. -/
  first₁ : ideal₁ 1 = firstOrderLift I₁ ξ₁
  /-- At every order `n`, the localized ideals glue via `projChartOverlapEquiv`. -/
  glued : ∀ n,
    ((ideal₀ n).map (algebraMap (PolyArtin k r n)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))).map
      (projChartOverlapEquiv (ArtinRing k n) r).toRingHom =
    (ideal₁ n).map (algebraMap (PolyArtin k r n)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))

section FormalTower

variable {k : Type u} [Field k] {r : ℕ} [NeZero r]

/-- Extract a `FlatLiftChain I₀ n` from a `GluedFormalCurveLift`. -/
def GluedFormalCurveLift.chain₀ {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) : FlatLiftChain I₀ n where
  ideal j := L.ideal₀ j.1
  base_eq := L.base₀
  step j := L.step₀ j.1

/-- Extract a `FlatLiftChain I₁ n` from a `GluedFormalCurveLift`. -/
def GluedFormalCurveLift.chain₁ {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) : FlatLiftChain I₁ n where
  ideal j := L.ideal₁ j.1
  base_eq := L.base₁
  step j := L.step₁ j.1

@[simp]
lemma GluedFormalCurveLift.chain₀_ideal {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) (j : Fin (n + 1)) :
    (L.chain₀ n).ideal j = L.ideal₀ j.1 := rfl

@[simp]
lemma GluedFormalCurveLift.chain₁_ideal {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) (j : Fin (n + 1)) :
    (L.chain₁ n).ideal j = L.ideal₁ j.1 := rfl

/-- Finite glued chain prefix used for recursive construction of `GluedFormalCurveLift`. -/
private structure GluedChainPrefix (I₀ I₁ : Ideal (MvPolynomial (Fin r) k)) (n : ℕ) where
  c₀ : FlatLiftChain I₀ n
  c₁ : FlatLiftChain I₁ n
  glued_last :
    ((c₀.ideal (Fin.last n)).map (algebraMap (PolyArtin k r n)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))).map
      (projChartOverlapEquiv (ArtinRing k n) r).toRingHom =
    (c₁.ideal (Fin.last n)).map (algebraMap (PolyArtin k r n)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n)))

/-- **Main Theorem of Pillar 2**: given locally regular glued chart ideals `(I₀, I₁)`, a glued
first-order normal section `(ξ₀, ξ₁)`, and `TwoChartNormalCechSurj`, there exists a complete
`GluedFormalCurveLift` to all orders `n : ℕ`. -/
theorem exists_gluedFormalCurveLift
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hreg₀ : IsLocallyRegularIdeal I₀) (hreg₁ : IsLocallyRegularIdeal I₁)
    (hcech : TwoChartNormalCechSurj I₀ I₁ hglue)
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀)
    (ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁)
    (hξ : NormalPairGlued I₀ I₁ hglue ξ₀ ξ₁) :
    Nonempty (GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) := by
  classical
  let pref0 : GluedChainPrefix I₀ I₁ 0 :=
    { c₀ := FlatLiftChain.base I₀
      c₁ := FlatLiftChain.base I₁
      glued_last := base_chain_glued hglue }
  let pref1 : GluedChainPrefix I₀ I₁ 1 :=
    { c₀ := (FlatLiftChain.base I₀).extend (firstOrderLift I₀ ξ₀)
        (firstOrderLift_isFlatLiftStep I₀ ξ₀)
      c₁ := (FlatLiftChain.base I₁).extend (firstOrderLift I₁ ξ₁)
        (firstOrderLift_isFlatLiftStep I₁ ξ₁)
      glued_last := by
        rw [FlatLiftChain.extend_ideal_last, FlatLiftChain.extend_ideal_last]
        exact firstOrderLift_glued hglue ξ₀ ξ₁ hξ }
  let nextPref : ∀ n, GluedChainPrefix I₀ I₁ n → GluedChainPrefix I₀ I₁ (n + 1) :=
    fun n p =>
      let hex := exists_glued_flatLift_succ hglue hreg₀ hreg₁ hcech p.c₀ p.c₁ p.glued_last
      let J₀ := hex.choose
      let J₁ := hex.choose_spec.choose
      let h := hex.choose_spec.choose_spec
      { c₀ := p.c₀.extend J₀ h.1
        c₁ := p.c₁.extend J₁ h.2.1
        glued_last := by
          rw [FlatLiftChain.extend_ideal_last, FlatLiftChain.extend_ideal_last]
          exact h.2.2 }
  have hnext₀ : ∀ n (p : GluedChainPrefix I₀ I₁ n),
      IsFlatLiftStep I₀ n (p.c₀.ideal (Fin.last n)) ((nextPref n p).c₀.ideal (Fin.last (n + 1))) :=
    fun n p => by
      dsimp only [nextPref]
      rw [FlatLiftChain.extend_ideal_last]
      exact (exists_glued_flatLift_succ hglue hreg₀ hreg₁ hcech
        p.c₀ p.c₁ p.glued_last).choose_spec.choose_spec.1
  have hnext₁ : ∀ n (p : GluedChainPrefix I₀ I₁ n),
      IsFlatLiftStep I₁ n (p.c₁.ideal (Fin.last n)) ((nextPref n p).c₁.ideal (Fin.last (n + 1))) :=
    fun n p => by
      dsimp only [nextPref]
      rw [FlatLiftChain.extend_ideal_last]
      exact (exists_glued_flatLift_succ hglue hreg₀ hreg₁ hcech
        p.c₀ p.c₁ p.glued_last).choose_spec.choose_spec.2.1
  let seq : (n : ℕ) → GluedChainPrefix I₀ I₁ n
    | 0 => pref0
    | m + 1 =>
      Nat.rec (motive := fun k => GluedChainPrefix I₀ I₁ (k + 1))
        pref1 (fun k prev => nextPref (k + 1) prev) m
  have hseq_step₀ : ∀ n, IsFlatLiftStep I₀ n
      ((seq n).c₀.ideal (Fin.last n)) ((seq (n + 1)).c₀.ideal (Fin.last (n + 1))) := fun n => by
    cases n with
    | zero =>
      change IsFlatLiftStep I₀ 0 ((FlatLiftChain.base I₀).ideal 0)
        (pref1.c₀.ideal (Fin.last 1))
      rw [show pref1.c₀.ideal (Fin.last 1) = firstOrderLift I₀ ξ₀ from
        FlatLiftChain.extend_ideal_last (FlatLiftChain.base I₀) (firstOrderLift I₀ ξ₀)
          (firstOrderLift_isFlatLiftStep I₀ ξ₀)]
      exact firstOrderLift_isFlatLiftStep I₀ ξ₀
    | succ m =>
      exact hnext₀ (m + 1) (seq (m + 1))
  have hseq_step₁ : ∀ n, IsFlatLiftStep I₁ n
      ((seq n).c₁.ideal (Fin.last n)) ((seq (n + 1)).c₁.ideal (Fin.last (n + 1))) := fun n => by
    cases n with
    | zero =>
      change IsFlatLiftStep I₁ 0 ((FlatLiftChain.base I₁).ideal 0)
        (pref1.c₁.ideal (Fin.last 1))
      rw [show pref1.c₁.ideal (Fin.last 1) = firstOrderLift I₁ ξ₁ from
        FlatLiftChain.extend_ideal_last (FlatLiftChain.base I₁) (firstOrderLift I₁ ξ₁)
          (firstOrderLift_isFlatLiftStep I₁ ξ₁)]
      exact firstOrderLift_isFlatLiftStep I₁ ξ₁
    | succ m =>
      exact hnext₁ (m + 1) (seq (m + 1))
  refine ⟨{
    ideal₀ := fun n => (seq n).c₀.ideal (Fin.last n)
    ideal₁ := fun n => (seq n).c₁.ideal (Fin.last n)
    base₀ := (seq 0).c₀.base_eq
    base₁ := (seq 0).c₁.base_eq
    step₀ := hseq_step₀
    step₁ := hseq_step₁
    first₀ := FlatLiftChain.extend_ideal_last (FlatLiftChain.base I₀) (firstOrderLift I₀ ξ₀)
      (firstOrderLift_isFlatLiftStep I₀ ξ₀)
    first₁ := FlatLiftChain.extend_ideal_last (FlatLiftChain.base I₁) (firstOrderLift I₁ ξ₁)
      (firstOrderLift_isFlatLiftStep I₁ ξ₁)
    glued := fun n => (seq n).glued_last
  }⟩

end FormalTower

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
