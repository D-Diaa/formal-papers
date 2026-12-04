module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.SmoothCover

/-!
# Zero-Nullstellensatz Affine Covers and Chart Surjectivity for Rational Combs

Over an algebraically closed field `k`, this module proves that the finite principal open covers
`coverElem0` of `U₀ = {X₀ ≠ 0}` and `coverElem1` of `U₁ = {Xᵣ ≠ 0}` constructed in
`CombAffineCover.SmoothCover` cover the rational comb `C : RationalComb k r s` (`r ≥ 2`)
algebraically:
`combIdeal0 C ⊔ Ideal.span (Set.range (coverElem0 hr C)) = ⊤` and
`combIdeal1 C ⊔ Ideal.span (Set.range (coverElem1 hr C)) = ⊤`.
The proof uses only 1-dimensional PID factoring in `k[X]` on the two endpoint charts of each
Veronese component, avoiding multivariate Nullstellensatz.

Using partition-of-unity gluing on these covers, it then proves that `evU0 C` surjects onto
`combChart0 C` and `evU1 C` surjects onto `combChart1 C`, yielding canonical `k`-algebra
isomorphisms `combQuot0Equiv` and `combQuot1Equiv`.

## Main declarations

* `AlgebraicGeometry.combIdeal_sup_cover_eq_top`: unified zero-Nullstellensatz cover theorem on
  any affine chart `{X_{row0} ≠ 0}` of a rational comb over an algebraically closed field.
* `AlgebraicGeometry.combIdeal0_sup_cover_eq_top`,
  `AlgebraicGeometry.combIdeal1_sup_cover_eq_top`: algebraic covering identities for `coverElem0`
  on `U₀` and `coverElem1` on `U₁`.
* `AlgebraicGeometry.evU0_surjective`, `AlgebraicGeometry.evU1_surjective`: surjectivity of the
  chart evaluation maps `evU0 C` and `evU1 C` onto `combChart0 C` and `combChart1 C`.
* `AlgebraicGeometry.combQuot0Equiv`, `AlgebraicGeometry.combQuot1Equiv`: canonical `k`-algebra
  isomorphisms `k[X₁, …, Xᵣ] / combIdeal0 C ≃ₐ[k] combChart0 C` and
  `k[Y₀, …, Y_{r-1}] / combIdeal1 C ≃ₐ[k] combChart1 C`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (nodePt compPt affineVeronesePt nodePt_eq_tooth
  eval_div_pow_eq_eval_compPt eval_linForm_affineVeronesePt)

section ZeroNullstellensatzCover

private theorem exists_pow_mem_of_map_away_eq_top {A : Type*} [CommRing A] {I : Ideal A}
    {s : A} (h : Ideal.map (algebraMap A (Localization.Away s)) I = ⊤) :
    ∃ N : ℕ, s ^ N ∈ I := by
  have h1 : (1 : Localization.Away s) ∈ Ideal.map (algebraMap A (Localization.Away s)) I := by
    rw [h]; trivial
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s)] at h1
  obtain ⟨⟨⟨x, hx⟩, ⟨_, m, rfl⟩⟩, hmul⟩ := h1
  have heq : algebraMap A (Localization.Away s) (s ^ m) =
      algebraMap A (Localization.Away s) x := by
    simpa using hmul
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp heq
  dsimp only at hk
  refine ⟨k + m, ?_⟩
  rw [pow_add, hk]
  exact Ideal.mul_mem_left I _ hx

private theorem eq_top_of_map_away_pair {A : Type*} [CommRing A] {I : Ideal A} {a b : A}
    (hpair : I ⊔ Ideal.span {a, b} = ⊤)
    (ha : Ideal.map (algebraMap A (Localization.Away a)) I = ⊤)
    (hb : Ideal.map (algebraMap A (Localization.Away b)) I = ⊤) :
    I = ⊤ := by
  obtain ⟨N, hN⟩ := exists_pow_mem_of_map_away_eq_top ha
  obtain ⟨M, hM⟩ := exists_pow_mem_of_map_away_eq_top hb
  by_contra hne
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hne
  have hPprime := hPmax.isPrime
  have haP : a ∈ P := hPprime.mem_of_pow_mem N (hIP hN)
  have hbP : b ∈ P := hPprime.mem_of_pow_mem M (hIP hM)
  have htop : (⊤ : Ideal A) ≤ P := by
    rw [← hpair]
    refine sup_le hIP (Ideal.span_le.mpr ?_)
    rintro x (rfl | rfl) <;> assumption
  exact hPmax.ne_top (top_le_iff.mp htop)

private theorem iInf_sup_eq_top {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I : ι → Ideal A) (K : Ideal A) (h : ∀ α, I α ⊔ K = ⊤) :
    (⨅ α, I α) ⊔ K = ⊤ := by
  cases nonempty_fintype ι
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPprime := hPmax.isPrime
  have hinf : (⨅ α, I α) ≤ P := le_sup_left.trans hle
  have hK : K ≤ P := le_sup_right.trans hle
  have hex : ∃ α, I α ≤ P := by
    by_contra hall
    have hpick : ∀ α, ∃ x ∈ I α, x ∉ P := fun α ↦ by
      by_contra hα
      exact hall ⟨α, fun x hx ↦ by_contra fun hxP ↦ hα ⟨x, hx, hxP⟩⟩
    choose x hxI hxP using hpick
    have hprod_in : (∏ α : ι, x α) ∈ ⨅ α, I α := by
      rw [Submodule.mem_iInf]
      intro α
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem x (Finset.mem_univ α)
      rw [hq]
      exact Ideal.mul_mem_right q (I α) (hxI α)
    have hprod_out : (∏ α : ι, x α) ∉ P :=
      Submonoid.prod_mem P.primeCompl fun α _ ↦ hxP α
    exact hprod_out (hinf hprod_in)
  obtain ⟨α, hα⟩ := hex
  exact hPmax.ne_top (top_le_iff.mp (by rw [← h α]; exact sup_le hα hK))

private theorem dvd_pow_of_roots_subset {k : Type*} [Field k] [IsAlgClosed k]
    {f : k[X]} (d : k[X]) (hd0 : d ≠ 0)
    (hroots : ∀ z : k, d.eval z = 0 → f.eval z = 0) :
    d ∣ f ^ d.natDegree := by
  induction hn : d.natDegree using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hu : IsUnit d := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hd0, hn]; rfl)
      rw [pow_zero]; exact hu.dvd
    · have hdeg_pos : 0 < d.degree := by
        rw [Polynomial.degree_eq_natDegree hd0, hn]
        exact_mod_cast Nat.pos_of_ne_zero h0
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d (ne_of_gt hdeg_pos)
      have hdvd_d : (Polynomial.X - Polynomial.C z) ∣ d := Polynomial.dvd_iff_isRoot.mpr hz
      have hdvd_f : (Polynomial.X - Polynomial.C z) ∣ f :=
        Polynomial.dvd_iff_isRoot.mpr (hroots z hz)
      obtain ⟨q, hq⟩ := hdvd_d
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hd0)
      have hdeg_q : q.natDegree < n := by
        have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hq0
        rw [← hq, hn, Polynomial.natDegree_X_sub_C] at hm; omega
      have hroots_q : ∀ w : k, q.eval w = 0 → f.eval w = 0 := fun w hw ↦
        hroots w (by rw [hq, Polynomial.eval_mul, hw, mul_zero])
      have hq_dvd : q ∣ f ^ q.natDegree := ih q.natDegree hdeg_q q hq0 hroots_q rfl
      have hpow : f ^ n = f * f ^ (n - 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr h0), pow_add, pow_one]
      have hq_dvd' : q ∣ f ^ (n - 1) := hq_dvd.trans (pow_dvd_pow f (by omega))
      rw [hq, hpow]
      exact mul_dvd_mul hdvd_f hq_dvd'

private theorem map_away_poly_eq_top_of_eval {k : Type*} [Field k] [IsAlgClosed k]
    {D : k[X]} (hD : D ≠ 0) {J : Ideal (Localization.Away D)}
    (heval : ∀ z : k, (hz : D.eval z ≠ 0) →
      ∃ x ∈ J, IsLocalization.Away.lift (g := Polynomial.evalRingHom z) D
        (isUnit_iff_ne_zero.mpr hz) x ≠ 0) :
    J = ⊤ := by
  let K : Ideal k[X] := Ideal.comap (algebraMap k[X] (Localization.Away D)) J
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (S := K)
  have hK_eq : K = Ideal.span {d} := hd
  have hpick : ∀ z : k, D.eval z ≠ 0 → ∃ p ∈ K, p.eval z ≠ 0 := fun z hz ↦ by
    obtain ⟨x, hxJ, hxne⟩ := heval z hz
    obtain ⟨m, p, hpm⟩ := IsLocalization.Away.surj D x
    refine ⟨p, ?_, ?_⟩
    · change algebraMap k[X] (Localization.Away D) p ∈ J
      rw [← hpm]
      exact Ideal.mul_mem_right _ J hxJ
    · have hlift := congrArg
        (IsLocalization.Away.lift (g := Polynomial.evalRingHom z) D (isUnit_iff_ne_zero.mpr hz)) hpm
      rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hlift
      change _ * (D.eval z) ^ m = p.eval z at hlift
      rw [← hlift]
      exact mul_ne_zero hxne (pow_ne_zero m hz)
  have hd0 : d ≠ 0 := by
    intro hdz
    have hex : ∃ z : k, D.eval z ≠ 0 := by
      by_contra hall
      have hall' : ∀ z : k, D.eval z = 0 := fun z ↦ by_contra fun hz ↦ hall ⟨z, hz⟩
      exact hD (Polynomial.funext fun z ↦ by rw [hall' z, Polynomial.eval_zero])
    obtain ⟨z, hz⟩ := hex
    obtain ⟨p, hpK, hpne⟩ := hpick z hz
    rw [hK_eq, hdz, Ideal.span_singleton_zero, Ideal.mem_bot] at hpK
    exact hpne (by rw [hpK, Polynomial.eval_zero])
  have hroots : ∀ z : k, d.eval z = 0 → D.eval z = 0 := fun z hdz ↦ by
    by_contra hDz
    obtain ⟨p, hpK, hpne⟩ := hpick z hDz
    rw [hK_eq, Ideal.mem_span_singleton] at hpK
    obtain ⟨q, rfl⟩ := hpK
    exact hpne (by rw [Polynomial.eval_mul, hdz, zero_mul])
  have hdvd : d ∣ D ^ d.natDegree := dvd_pow_of_roots_subset d hd0 hroots
  have hmemK : D ^ d.natDegree ∈ K := by
    rw [hK_eq, Ideal.mem_span_singleton]; exact hdvd
  have hmemJ : algebraMap k[X] (Localization.Away D) (D ^ d.natDegree) ∈ J := hmemK
  have hu : IsUnit (algebraMap k[X] (Localization.Away D) (D ^ d.natDegree)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit D).pow d.natDegree
  exact Ideal.eq_top_of_isUnit_mem J hmemJ hu

variable {k : Type*} [Field k] {r s : ℕ}

private noncomputable def revCompPoly (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) : k[X] :=
  ∑ j : Fin (r + 1), Polynomial.C (C.comp α row0 j) * Polynomial.X ^ (r - j.val)

private theorem revCompPoly_eval (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (t : k) :
    (revCompPoly C α row0).eval t = (C.comp α).mulVec (veroneseHom r t 1) row0 := by
  rw [revCompPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.mulVec, dotProduct, veroneseHom_apply, one_pow, mul_one]

private theorem ker_aeval_veronesePow_poly (hr : 2 ≤ r) :
    RingHom.ker (MvPolynomial.aeval (R := k) (S₁ := k[X])
      (fun i : Fin r ↦ Polynomial.X ^ (i.val + 1))).toRingHom =
      Ideal.span (Set.range (veroneseRegSeq (k := k) hr)) :=
  ker_aeval_veronesePow hr (t := (Polynomial.X : k[X])) (by
    have hid : (Polynomial.aeval (Polynomial.X : k[X]) : k[X] →ₐ[k] k[X]) = AlgHom.id k k[X] := by
      apply Polynomial.algHom_ext; simp
    rw [hid]; exact Function.injective_id)

private theorem ker_aeval_veronesePowRev_poly (hr : 2 ≤ r) :
    RingHom.ker (MvPolynomial.aeval (R := k) (S₁ := k[X])
      (fun i : Fin r ↦ Polynomial.X ^ ((Fin.rev i).val + 1))).toRingHom =
      Ideal.span (Set.range (veroneseRegSeqRev (k := k) hr)) := by
  let e : MvPolynomial (Fin r) k ≃ₐ[k] MvPolynomial (Fin r) k :=
    MvPolynomial.renameEquiv k Fin.revPerm
  let φ₀ : MvPolynomial (Fin r) k →ₐ[k] k[X] :=
    MvPolynomial.aeval (fun i : Fin r ↦ Polynomial.X ^ (i.val + 1))
  let φr : MvPolynomial (Fin r) k →ₐ[k] k[X] :=
    MvPolynomial.aeval (fun i : Fin r ↦ Polynomial.X ^ ((Fin.rev i).val + 1))
  have hcomp : φ₀.comp e.toAlgHom = φr := by
    apply MvPolynomial.algHom_ext; intro i
    simp [φ₀, φr, e]
  have hker : RingHom.ker φr.toRingHom = Ideal.map e.symm.toRingHom (RingHom.ker φ₀.toRingHom) := by
    ext f
    rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
    constructor
    · intro hf
      refine ⟨e f, ?_, e.symm_apply_apply f⟩
      change φ₀ (e.toAlgHom f) = 0
      rw [← AlgHom.comp_apply, hcomp]; exact hf
    · rintro ⟨g, hg, rfl⟩
      change φr (e.symm g) = 0
      rw [← hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]; exact hg
  rw [hker, ker_aeval_veronesePow_poly hr, Ideal.map_span, ← Set.range_comp]
  rfl

private theorem lift_eval_invSelf (p : Fin r → k) (L : MvPolynomial (Fin r) k)
    (hLp : MvPolynomial.eval p L ≠ 0) :
    IsLocalization.Away.lift (S := Localization.Away L) (g := MvPolynomial.eval p) L
      (isUnit_iff_ne_zero.mpr hLp) (IsLocalization.Away.invSelf L) = (MvPolynomial.eval p L)⁻¹ := by
  let evp : Localization.Away L →+* k :=
    IsLocalization.Away.lift (g := MvPolynomial.eval p) L (isUnit_iff_ne_zero.mpr hLp)
  refine mul_left_cancel₀ hLp ?_
  calc MvPolynomial.eval p L * evp (IsLocalization.Away.invSelf L)
      = evp (algebraMap (MvPolynomial (Fin r) k) (Localization.Away L) L) *
          evp (IsLocalization.Away.invSelf L) := by
        rw [IsLocalization.Away.lift_eq]
    _ = evp (algebraMap (MvPolynomial (Fin r) k) (Localization.Away L) L *
          IsLocalization.Away.invSelf L) := (map_mul _ _ _).symm
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
    _ = MvPolynomial.eval p L * (MvPolynomial.eval p L)⁻¹ := (mul_inv_cancel₀ hLp).symm

private theorem map_away_sup_eq_top_of_poly_chart [IsAlgClosed k]
    {Iα K : Ideal (MvPolynomial (Fin r) k)} {L F : MvPolynomial (Fin r) k}
    (e : Localization.Away L ≃ₐ[k] Localization.Away F)
    {D : k[X]} (hD : D ≠ 0)
    (φ : MvPolynomial (Fin r) k →ₐ[k] k[X])
    (hφF : φ F = D)
    (idx : Fin r) (hφX : φ (MvPolynomial.X idx) = Polynomial.X)
    (hker : Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F))
        (RingHom.ker φ.toRingHom) ≤
      Ideal.map e.toRingHom
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away L)) Iα))
    (heval : ∀ z : k, D.eval z ≠ 0 →
      ∃ (p : Fin r → k) (hLp : MvPolynomial.eval p L ≠ 0),
        (∀ j : Fin r, (φ (MvPolynomial.X j)).eval z =
          IsLocalization.Away.lift (g := MvPolynomial.eval p) L (isUnit_iff_ne_zero.mpr hLp)
            (e.symm (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
              (MvPolynomial.X j)))) ∧
        ∃ q ∈ K, MvPolynomial.eval p q ≠ 0) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away L)) (Iα ⊔ K) = ⊤ := by
  have hF_unit : IsUnit (((IsScalarTower.toAlgHom k k[X]
      (Localization.Away D)).comp φ).toRingHom F) := by
    change IsUnit (algebraMap k[X] (Localization.Away D) (φ F))
    rw [hφF]; exact IsLocalization.Away.algebraMap_isUnit D
  let Φ : Localization.Away F →ₐ[k] Localization.Away D :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away F)
      (f := (IsScalarTower.toAlgHom k k[X] (Localization.Away D)).comp φ) F hF_unit
  let ψ : MvPolynomial (Fin r) k →ₐ[k] Localization.Away D :=
    (Φ.comp e.toAlgHom).comp
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away L))
  have hkerΦ : RingHom.ker Φ.toRingHom ≤
      Ideal.map e.toRingHom (Ideal.map (algebraMap _ _) Iα) := by
    have hker1 : RingHom.ker Φ.toRingHom =
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F))
          (RingHom.ker ((algebraMap k[X] (Localization.Away D)).comp φ.toRingHom)) :=
      (map_ker_localization_away F _ hF_unit).symm
    have hinj : Function.Injective (algebraMap k[X] (Localization.Away D)) :=
      IsLocalization.injective (Localization.Away D)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hD))
    have hker2 : RingHom.ker ((algebraMap k[X] (Localization.Away D)).comp φ.toRingHom) =
        RingHom.ker φ.toRingHom := by
      ext f; simp only [RingHom.mem_ker, RingHom.comp_apply]
      exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
    rw [hker1, hker2]
    exact hker
  have hψ_top : Ideal.map ψ.toRingHom K = ⊤ := by
    refine map_away_poly_eq_top_of_eval hD fun z hz ↦ ?_
    obtain ⟨p, hLp, hX, q, hqK, hqne⟩ := heval z hz
    let evp : Localization.Away L →+* k :=
      IsLocalization.Away.lift (g := MvPolynomial.eval p) L (isUnit_iff_ne_zero.mpr hLp)
    let evz : Localization.Away D →+* k :=
      IsLocalization.Away.lift (g := Polynomial.evalRingHom z) D (isUnit_iff_ne_zero.mpr hz)
    have hev_eq : evz.comp Φ.toRingHom = evp.comp e.symm.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers F)
      apply MvPolynomial.ringHom_ext
      · intro c
        change evz (Φ (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
            (MvPolynomial.C c))) =
          evp (e.symm (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
            (MvPolynomial.C c)))
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Localization.Away F),
          AlgHom.commutes, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k k[X] (Localization.Away D),
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Localization.Away L),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
          IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
        change (Polynomial.C c).eval z = MvPolynomial.eval p (MvPolynomial.C c)
        rw [Polynomial.eval_C, MvPolynomial.eval_C]
      · intro j
        change evz (Φ (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
            (MvPolynomial.X j))) =
          evp (e.symm (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
            (MvPolynomial.X j)))
        have hL : Φ (algebraMap (MvPolynomial (Fin r) k) (Localization.Away F)
            (MvPolynomial.X j)) =
            algebraMap k[X] (Localization.Away D) (φ (MvPolynomial.X j)) := by
          dsimp only [Φ]
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          rfl
        rw [hL, IsLocalization.Away.lift_eq]
        exact hX j
    have hψz : ∀ f : MvPolynomial (Fin r) k, evz (ψ f) = MvPolynomial.eval p f := fun f ↦ by
      change (evz.comp Φ.toRingHom) (e (algebraMap _ _ f)) = _
      rw [hev_eq]
      change evp (e.symm (e (algebraMap _ _ f))) = _
      rw [e.symm_apply_apply]
      exact IsLocalization.Away.lift_eq (g := MvPolynomial.eval p) L
        (isUnit_iff_ne_zero.mpr hLp) f
    refine ⟨ψ q, Ideal.mem_map_of_mem _ hqK, ?_⟩
    rw [hψz q]; exact hqne
  have h1_mem : (1 : Localization.Away D) ∈ Ideal.map ψ.toRingHom K := by rw [hψ_top]; trivial
  have hmap_eq : Ideal.map ψ.toRingHom K =
      Ideal.map Φ.toRingHom (Ideal.map e.toRingHom (Ideal.map (algebraMap _ _) K)) := by
    rw [Ideal.map_map, Ideal.map_map]; rfl
  rw [hmap_eq] at h1_mem
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨m, p, hpm⟩ := IsLocalization.Away.surj D y
    let q : MvPolynomial (Fin r) k := Polynomial.aeval (MvPolynomial.X idx) p
    have hφ_q : φ q = p := by
      have hcomp : φ.comp (Polynomial.aeval (MvPolynomial.X idx)) = AlgHom.id k k[X] := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.id_apply, hφX]
      exact AlgHom.congr_fun hcomp p
    refine ⟨algebraMap _ _ q * IsLocalization.Away.invSelf F ^ m, ?_⟩
    have hmul : Φ (algebraMap _ _ q * IsLocalization.Away.invSelf F ^ m) *
        algebraMap k[X] (Localization.Away D) D ^ m =
        algebraMap k[X] (Localization.Away D) p := by
      have hF_eq : Φ (algebraMap _ _ F) = algebraMap k[X] (Localization.Away D) D := by
        dsimp only [Φ]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change algebraMap k[X] (Localization.Away D) (φ F) = _; rw [hφF]
      have hq_eq : Φ (algebraMap _ _ q) = algebraMap k[X] (Localization.Away D) p := by
        dsimp only [Φ]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change algebraMap k[X] (Localization.Away D) (φ q) = _; rw [hφ_q]
      rw [map_mul, hq_eq, mul_assoc, ← hF_eq, ← map_pow, ← map_mul, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf F), IsLocalization.Away.mul_invSelf, one_pow,
        map_one, mul_one]
    have huD : IsUnit (algebraMap k[X] (Localization.Away D) D ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit D).pow m
    exact huD.mul_left_inj.mp (hmul.trans hpm.symm)
  rw [Ideal.mem_map_iff_of_surjective Φ.toRingHom hΦ_surj] at h1_mem
  obtain ⟨y, hyK, hy1⟩ := h1_mem
  have h1my : 1 - y ∈ RingHom.ker Φ.toRingHom := by
    change Φ y = 1 at hy1
    change Φ (1 - y) = 0; rw [map_sub, map_one, hy1, sub_self]
  have h1_sup : (1 : Localization.Away F) ∈
      Ideal.map e.toRingHom (Ideal.map (algebraMap _ _) (Iα ⊔ K)) := by
    rw [Ideal.map_sup, Ideal.map_sup]
    have : (1 : Localization.Away F) = (1 - y) + y := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (hkerΦ h1my)) (Ideal.mem_sup_right hyK)
  have h1_loc : (1 : Localization.Away L) ∈ Ideal.map (algebraMap _ _) (Iα ⊔ K) := by
    have := Ideal.mem_map_of_mem e.symm.toRingHom h1_sup
    rw [Ideal.map_map] at this
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rw [hcomp, Ideal.map_id] at this
    simpa using this
  exact Ideal.eq_top_of_isUnit_mem _ h1_loc isUnit_one

/-- Over an algebraically closed field `k`, unified zero-Nullstellensatz cover theorem on any
affine chart `{X_{row0} ≠ 0}`: an ideal `K` containing all smooth open denominators and
nonvanishing at every node generates the unit ideal together with the comb ideal. -/
theorem combIdeal_sup_cover_eq_top [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (hinf : ∀ α, (C.comp α).mulVec (veroneseHom r 0 1) row0 ≠ 0)
    {K : Ideal (MvPolynomial (Fin r) k)}
    (hsmooth : ∀ u : SmoothOpenIdx r s, smoothOpenElem C row0 u ∈ K)
    (hnodes : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ q ∈ K, MvPolynomial.eval (compPt C 0 row0 1 (C.spinePt i m)) q ≠ 0) :
    (⨅ α : Fin (s + 1), RingHom.ker (evChartComp C α row0).toRingHom) ⊔ K = ⊤ := by
  refine iInf_sup_eq_top _ K fun α ↦ ?_
  let Iα := RingHom.ker (evChartComp C α row0).toRingHom
  let L0 := linForm (C.comp α) row0 0
  let Lr := linForm (C.comp α) row0 (Fin.last r)
  have hpair : (Iα ⊔ K) ⊔ Ideal.span {L0, Lr} = ⊤ := by
    have hmin := minorIdeal_sup_endpoints_eq_top (C.comp_det_ne_zero α) row0
    rw [minorIdeal_eq_compIdeal hr C α row0 (hrow α)] at hmin
    exact top_le_iff.mp (by rw [← hmin]; exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  refine eq_top_of_map_away_pair hpair ?_ ?_
  · -- Endpoint 0: `D(linForm (C.comp α) row0 0)` via `veroneseChartEquiv ... 0` and PID `k[X]`.
    let φ0 : MvPolynomial (Fin r) k →ₐ[k] k[X] :=
      MvPolynomial.aeval (fun i : Fin r ↦ Polynomial.X ^ (i.val + 1))
    have hφ0_hom : ∀ j : Fin (r + 1), φ0 (homCoord r 0 j) = Polynomial.X ^ j.val := fun j ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · rw [homCoord_self, map_one, Fin.val_zero, pow_zero]
      · rw [show i.succ = (0 : Fin (r + 1)).succAbove i from (congrFun Fin.succAbove_zero i).symm,
          homCoord_succAbove]; simp [φ0]
    have hD0_sum : compPoly C α row0 =
        ∑ j : Fin (r + 1), Polynomial.C (C.comp α row0 j) * Polynomial.X ^ j.val := by
      ext n
      rw [compPoly_coeff]
      change _ = Polynomial.lcoeff k n
        (∑ j : Fin (r + 1), Polynomial.C (C.comp α row0 j) * Polynomial.X ^ j.val)
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
        mul_one, mul_zero]
      split_ifs with hn
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro b _ hne
          have : n ≠ b.val := fun h ↦ hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have : n ≠ b.val := fun h ↦ hn (h ▸ b.isLt)
        simp [this]
    have hφ0_F0 : φ0 (chartDenom (C.comp α) row0 0) = compPoly C α row0 := by
      rw [chartDenom_def, map_sum, hD0_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.aeval_C, hφ0_hom j]; rfl
    refine map_away_sup_eq_top_of_poly_chart
      (veroneseChartEquiv (C.comp α) (C.comp_det_ne_zero α) row0 0) (hrow α) φ0 hφ0_F0
      ⟨0, by omega⟩ (by simp [φ0]) ?_ ?_
    · rw [ker_aeval_veronesePow_poly hr,
        map_compIdeal_veroneseChartEquiv_zero hr C α row0 (hrow α), Ideal.map_span, Set.range_comp]
    · intro z hz
      have hw : (C.comp α).mulVec (veroneseHom r 1 z) row0 ≠ 0 := by
        rwa [← compPoly_eval C α row0 z]
      let p := compPt C α row0 1 z
      have hL0p : MvPolynomial.eval p L0 ≠ 0 := by
        change MvPolynomial.eval (affineVeronesePt (C.comp α) row0 1 z)
          (linForm (C.comp α) row0 0) ≠ 0
        rw [eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 1 z hw 0]
        simp only [veroneseHom_apply, one_pow, Fin.val_zero, pow_zero, mul_one]
        exact div_ne_zero one_ne_zero hw
      refine ⟨p, hL0p, fun j ↦ ?_, ?_⟩
      · rw [veroneseChartEquiv_symm_X, map_mul, IsLocalization.Away.lift_eq,
          lift_eval_invSelf p L0 hL0p, show φ0 (MvPolynomial.X j) = Polynomial.X ^ (j.val + 1) by
            simp [φ0]]
        change (Polynomial.X ^ (j.val + 1)).eval z =
          MvPolynomial.eval (affineVeronesePt (C.comp α) row0 1 z)
            (linForm (C.comp α) row0 ((0 : Fin (r + 1)).succAbove j)) *
          (MvPolynomial.eval (affineVeronesePt (C.comp α) row0 1 z)
            (linForm (C.comp α) row0 0))⁻¹
        rw [Polynomial.eval_pow, Polynomial.eval_X,
          eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 1 z hw,
          eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 1 z hw]
        simp only [veroneseHom_apply, one_pow, one_mul, Fin.val_zero, pow_zero,
          Fin.succAbove_zero, Fin.val_succ]
        field_simp [hw]
      · by_cases hnode : ∃ (i : Fin s) (m : Fin (r + 2)), p = compPt C 0 row0 1 (C.spinePt i m)
        · obtain ⟨i, m, hpm⟩ := hnode
          obtain ⟨q, hqK, hqne⟩ := hnodes i m
          exact ⟨q, hqK, hpm.symm ▸ hqne⟩
        · have hnot : ∀ i m, p ≠ compPt C 0 row0 1 (C.spinePt i m) := fun i m h ↦ hnode ⟨i, m, h⟩
          obtain ⟨f, hne⟩ := exists_smoothOpenElem_ne_zero_of_not_node (by omega) C α row0 false
            1 z (Or.inl one_ne_zero) one_ne_zero hw hnot
          exact ⟨smoothOpenElem C row0 (α, false, f), hsmooth (α, false, f), hne⟩
  · -- Endpoint `r`: `D(linForm (C.comp α) row0 (Fin.last r))` via `veroneseChartEquiv`.
    have hDr : revCompPoly C α row0 ≠ 0 := fun h0 ↦ hinf α (by
      rw [← revCompPoly_eval C α row0 0, h0, Polynomial.eval_zero])
    let φr : MvPolynomial (Fin r) k →ₐ[k] k[X] :=
      MvPolynomial.aeval (fun i : Fin r ↦ Polynomial.X ^ ((Fin.rev i).val + 1))
    have hφr_hom : ∀ j : Fin (r + 1), φr (homCoord r (Fin.last r) j) =
        Polynomial.X ^ (r - j.val) := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [homCoord_self, map_one, Fin.val_last, Nat.sub_self, pow_zero]
      · conv_lhs =>
          rw [show i.castSucc = (Fin.last r).succAbove i from
            (congrFun Fin.succAbove_last i).symm, homCoord_succAbove]
        simp only [φr, MvPolynomial.aeval_X, Fin.val_rev, Fin.val_castSucc]
        congr 1; omega
    have hφr_Fr : φr (chartDenom (C.comp α) row0 (Fin.last r)) = revCompPoly C α row0 := by
      rw [chartDenom_def, map_sum, revCompPoly]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.aeval_C, hφr_hom j]; rfl
    refine map_away_sup_eq_top_of_poly_chart
      (veroneseChartEquiv (C.comp α) (C.comp_det_ne_zero α) row0 (Fin.last r)) hDr φr hφr_Fr
      ⟨r - 1, by omega⟩ (by
        simp only [φr, MvPolynomial.aeval_X, Fin.val_rev]
        have : r - (r - 1 + 1) + 1 = 1 := by omega
        rw [this, pow_one]) ?_ ?_
    · rw [ker_aeval_veronesePowRev_poly hr,
        map_compIdeal_veroneseChartEquiv_last hr C α row0 (hrow α), Ideal.map_span, Set.range_comp]
    · intro t ht
      have hw : (C.comp α).mulVec (veroneseHom r t 1) row0 ≠ 0 := by
        rwa [← revCompPoly_eval C α row0 t]
      let p := compPt C α row0 t 1
      have hLrp : MvPolynomial.eval p Lr ≠ 0 := by
        change MvPolynomial.eval (affineVeronesePt (C.comp α) row0 t 1)
          (linForm (C.comp α) row0 (Fin.last r)) ≠ 0
        rw [eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 t 1 hw (Fin.last r)]
        simp only [veroneseHom_apply, Fin.val_last, Nat.sub_self, pow_zero, one_pow, one_mul]
        exact div_ne_zero one_ne_zero hw
      refine ⟨p, hLrp, fun j ↦ ?_, ?_⟩
      · rw [veroneseChartEquiv_symm_X, map_mul, IsLocalization.Away.lift_eq,
          lift_eval_invSelf p Lr hLrp,
          show φr (MvPolynomial.X j) = Polynomial.X ^ ((Fin.rev j).val + 1) by simp [φr]]
        change (Polynomial.X ^ ((Fin.rev j).val + 1)).eval t =
          MvPolynomial.eval (affineVeronesePt (C.comp α) row0 t 1)
            (linForm (C.comp α) row0 ((Fin.last r).succAbove j)) *
          (MvPolynomial.eval (affineVeronesePt (C.comp α) row0 t 1)
            (linForm (C.comp α) row0 (Fin.last r)))⁻¹
        rw [Polynomial.eval_pow, Polynomial.eval_X,
          eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 t 1 hw,
          eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 t 1 hw]
        simp only [veroneseHom_apply, one_pow, mul_one, Fin.val_last, Nat.sub_self, pow_zero,
          Fin.succAbove_last, Fin.val_castSucc, Fin.val_rev]
        have hexp : r - (j.val + 1) + 1 = r - j.val := by omega
        rw [hexp]; field_simp [hw]
      · by_cases hnode : ∃ (i : Fin s) (m : Fin (r + 2)), p = compPt C 0 row0 1 (C.spinePt i m)
        · obtain ⟨i, m, hpm⟩ := hnode
          obtain ⟨q, hqK, hqne⟩ := hnodes i m
          exact ⟨q, hqK, hpm.symm ▸ hqne⟩
        · have hnot : ∀ i m, p ≠ compPt C 0 row0 1 (C.spinePt i m) := fun i m h ↦ hnode ⟨i, m, h⟩
          obtain ⟨f, hne⟩ := exists_smoothOpenElem_ne_zero_of_not_node (by omega) C α row0 true
            t 1 (Or.inr one_ne_zero) one_ne_zero hw hnot
          exact ⟨smoothOpenElem C row0 (α, true, f), hsmooth (α, true, f), hne⟩

/-- Over an algebraically closed field `k`, the finite principal open family `coverElem0 hr C`
covers `C ∩ U₀` algebraically. -/
theorem combIdeal0_sup_cover_eq_top [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    combIdeal0 C ⊔ Ideal.span (Set.range (coverElem0 hr C)) = ⊤ := by
  rw [combIdeal0_eq_iInf]
  exact combIdeal_sup_cover_eq_top hr C 0 (fun α ↦ compF_ne_zero C α) C.inf_X0_ne_zero
    (fun u ↦ Ideal.subset_span ⟨Sum.inl u, rfl⟩)
    (fun i m ↦ ⟨sNode0 hr C i m, Ideal.subset_span ⟨Sum.inr (i, m), rfl⟩,
      sNode0_eval_ne_zero hr C i m⟩)

/-- Over an algebraically closed field `k`, the finite principal open family `coverElem1 hr C`
covers `C ∩ U₁` algebraically. -/
theorem combIdeal1_sup_cover_eq_top [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    combIdeal1 C ⊔ Ideal.span (Set.range (coverElem1 hr C)) = ⊤ := by
  rw [combIdeal1_eq_iInf]
  exact combIdeal_sup_cover_eq_top hr C (Fin.last r) (fun α ↦ compG_ne_zero C α) C.inf_Xr_ne_zero
    (fun u ↦ Ideal.subset_span ⟨Sum.inl u, rfl⟩)
    (fun i m ↦ ⟨sNode1 hr C i m, Ideal.subset_span ⟨Sum.inr (i, m), rfl⟩,
      sNode1_eval_ne_zero hr C i m⟩)

end ZeroNullstellensatzCover

section ChartSurjectivity

variable {k : Type*} [Field k] {r s : ℕ}

private theorem exists_node_local_lift
    {I : Fin (s + 1) → Ideal (MvPolynomial (Fin r) k)}
    {sNode : MvPolynomial (Fin r) k} {pt : Fin r → k} {i : Fin s}
    {f : Fin (s + 1) → MvPolynomial (Fin r) k}
    (hval : MvPolynomial.eval pt (f 0 - f i.succ) = 0)
    (hmax : Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode))
        (mvMaxIdeal pt) =
      Ideal.map (algebraMap _ _) (I 0) ⊔ Ideal.map (algebraMap _ _) (I i.succ))
    (hother : ∀ α : Fin (s + 1), α ≠ 0 → α ≠ i.succ →
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode)) (I α) = ⊤) :
    ∃ h : Localization.Away sNode, ∀ α,
      h - algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode) (f α) ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode)) (I α) := by
  have hmem : algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode) (f 0 - f i.succ) ∈
      Ideal.map (algebraMap _ _) (I 0) ⊔ Ideal.map (algebraMap _ _) (I i.succ) := by
    rw [← hmax]
    exact Ideal.mem_map_of_mem _ ((mem_mvMaxIdeal_iff pt _).mpr hval)
  rw [Submodule.mem_sup] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  refine ⟨(algebraMap _ _ (f 0) - a : Localization.Away sNode), fun α ↦ ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    have hsub : (algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode) (f 0) - a) -
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode) (f 0) = -a := by ring
    rw [hsub]; exact Submodule.neg_mem _ ha
  · by_cases hαi : α = i.succ
    · subst hαi
      have hsub : (algebraMap (MvPolynomial (Fin r) k) (Localization.Away sNode) (f 0) - a) -
          algebraMap _ _ (f i.succ) = b := by
        rw [map_sub] at hab; linear_combination -hab
      rw [hsub]; exact hb
    · rw [hother α hα0 hαi]; trivial

/-- Over an algebraically closed field, the affine chart evaluation map `evU0 C` surjects onto
the glued coordinate algebra `combChart0 C`. -/
theorem evU0_surjective [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    {g : Fin (s + 1) → RatFunc k} (hg : g ∈ combChart0 C) :
    ∃ F : MvPolynomial (Fin r) k, evU0 C F = g := by
  rcases hg with ⟨hg1, hg2⟩
  have hcomp : ∀ α : Fin (s + 1), ∃ f : MvPolynomial (Fin r) k, evU0Comp C α f = g α := fun α ↦
    evU0Comp_surjective C α (g α) (hg1 α)
  choose f hf using hcomp
  have hcov : (⨅ α, compIdeal0 C α) ⊔ Ideal.span (Set.range (coverElem0 hr C)) = ⊤ := by
    rw [← combIdeal0_eq_iInf]; exact combIdeal0_sup_cover_eq_top hr C
  obtain ⟨F, hF⟩ := exists_global_lift_of_local_cover (compIdeal0 C) (coverElem0 hr C) hcov f
    (fun u ↦ match u with
      | Sum.inl v =>
          ⟨algebraMap _ _ (f v.1), fun α ↦ by
            by_cases hα : α = v.1
            · subst hα; rw [sub_self]; exact Ideal.zero_mem _
            · change _ ∈ Ideal.map (algebraMap (MvPolynomial (Fin r) k)
                  (Localization.Away (smoothOpenElem C 0 v)))
                (RingHom.ker (evChartComp C α 0).toRingHom)
              rw [smoothOpenElem_other_compIdeal_eq_top C 0 v hα (compF_ne_zero C α)]
              trivial⟩
      | Sum.inr ⟨i, m⟩ => by
          have hval : MvPolynomial.eval (nodePt C 0 i m) (f 0 - f i.succ) = 0 := by
            rw [map_sub]
            obtain ⟨N₀, P₀, _, hP₀⟩ := (mem_compChart0_iff C 0 _).mp (hg1 0)
            obtain ⟨N₁, P₁, _, hP₁⟩ := (mem_compChart0_iff C i.succ _).mp (hg1 i.succ)
            have h0' : MvPolynomial.eval (nodePt C 0 i m) (f 0) =
                evalCompChart0 C 0 (C.spinePt i m) (compF_eval_spine_ne_zero C i m)
                  ⟨g 0, hg1 0⟩ := by
              rw [evalCompChart0_eq C 0 _ _ ⟨g 0, hg1 0⟩ N₀ P₀ hP₀]
              exact (eval_div_pow_eq_eval_compPt C 0 0 (C.spinePt i m)
                (by simpa [compF_def] using compF_eval_spine_ne_zero C i m) (f 0) N₀ P₀
                ((hf 0).trans hP₀)).symm
            have h1' : MvPolynomial.eval (nodePt C 0 i m) (f i.succ) =
                evalCompChart0 C i.succ (C.toothPt i m) (compF_eval_tooth_ne_zero C i m)
                  ⟨g i.succ, hg1 i.succ⟩ := by
              rw [nodePt_eq_tooth,
                evalCompChart0_eq C i.succ _ _ ⟨g i.succ, hg1 i.succ⟩ N₁ P₁ hP₁]
              exact (eval_div_pow_eq_eval_compPt C i.succ 0 (C.toothPt i m)
                (by simpa [compF_def] using compF_eval_tooth_ne_zero C i m) (f i.succ) N₁ P₁
                ((hf i.succ).trans hP₁)).symm
            rw [h0', h1', hg2 hg1 i m, sub_self]
          exact exists_node_local_lift hval (map_mvMaxIdeal_eq_sup_sNode0 hr C i m)
            (sNode0_other_compIdeal_eq_top hr C i m))
  refine ⟨F, funext fun α ↦ ?_⟩
  rw [evU0_apply]
  have hsub : evU0Comp C α (F - f α) = 0 := hF α
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub.trans (hf α)

/-- Over an algebraically closed field, the affine chart evaluation map `evU1 C` surjects onto
the glued coordinate algebra `combChart1 C`. -/
theorem evU1_surjective [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    {g : Fin (s + 1) → RatFunc k} (hg : g ∈ combChart1 C) :
    ∃ F : MvPolynomial (Fin r) k, evU1 C F = g := by
  rcases hg with ⟨hg1, hg2⟩
  have hcomp : ∀ α : Fin (s + 1), ∃ f : MvPolynomial (Fin r) k, evU1Comp C α f = g α := fun α ↦
    evU1Comp_surjective C α (g α) (hg1 α)
  choose f hf using hcomp
  have hcov : (⨅ α, compIdeal1 C α) ⊔ Ideal.span (Set.range (coverElem1 hr C)) = ⊤ := by
    rw [← combIdeal1_eq_iInf]; exact combIdeal1_sup_cover_eq_top hr C
  obtain ⟨F, hF⟩ := exists_global_lift_of_local_cover (compIdeal1 C) (coverElem1 hr C) hcov f
    (fun u ↦ match u with
      | Sum.inl v =>
          ⟨algebraMap _ _ (f v.1), fun α ↦ by
            by_cases hα : α = v.1
            · subst hα; rw [sub_self]; exact Ideal.zero_mem _
            · change _ ∈ Ideal.map (algebraMap (MvPolynomial (Fin r) k)
                  (Localization.Away (smoothOpenElem C (Fin.last r) v)))
                (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom)
              rw [smoothOpenElem_other_compIdeal_eq_top C (Fin.last r) v hα (compG_ne_zero C α)]
              trivial⟩
      | Sum.inr ⟨i, m⟩ => by
          have hval : MvPolynomial.eval (nodePt C (Fin.last r) i m) (f 0 - f i.succ) = 0 := by
            rw [map_sub]
            obtain ⟨N₀, P₀, _, hP₀⟩ := (mem_compChart1_iff C 0 _).mp (hg1 0)
            obtain ⟨N₁, P₁, _, hP₁⟩ := (mem_compChart1_iff C i.succ _).mp (hg1 i.succ)
            have h0' : MvPolynomial.eval (nodePt C (Fin.last r) i m) (f 0) =
                evalCompChart1 C 0 (C.spinePt i m) (compG_eval_spine_ne_zero C i m)
                  ⟨g 0, hg1 0⟩ := by
              rw [evalCompChart1_eq C 0 _ _ ⟨g 0, hg1 0⟩ N₀ P₀ hP₀]
              exact (eval_div_pow_eq_eval_compPt C 0 (Fin.last r) (C.spinePt i m)
                (by simpa [compG_def] using compG_eval_spine_ne_zero C i m) (f 0) N₀ P₀
                ((hf 0).trans hP₀)).symm
            have h1' : MvPolynomial.eval (nodePt C (Fin.last r) i m) (f i.succ) =
                evalCompChart1 C i.succ (C.toothPt i m) (compG_eval_tooth_ne_zero C i m)
                  ⟨g i.succ, hg1 i.succ⟩ := by
              rw [nodePt_eq_tooth,
                evalCompChart1_eq C i.succ _ _ ⟨g i.succ, hg1 i.succ⟩ N₁ P₁ hP₁]
              exact (eval_div_pow_eq_eval_compPt C i.succ (Fin.last r) (C.toothPt i m)
                (by simpa [compG_def] using compG_eval_tooth_ne_zero C i m) (f i.succ) N₁ P₁
                ((hf i.succ).trans hP₁)).symm
            rw [h0', h1', hg2 hg1 i m, sub_self]
          exact exists_node_local_lift hval (map_mvMaxIdeal_eq_sup_sNode1 hr C i m)
            (sNode1_other_compIdeal_eq_top hr C i m))
  refine ⟨F, funext fun α ↦ ?_⟩
  rw [evU1_apply]
  have hsub : evU1Comp C α (F - f α) = 0 := hF α
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub.trans (hf α)

/-- Over an algebraically closed field `k`, canonical `k`-algebra isomorphism
`k[X₁, …, Xᵣ] / combIdeal0 C ≃ₐ[k] combChart0 C`. -/
noncomputable def combQuot0Equiv [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    (MvPolynomial (Fin r) k ⧸ combIdeal0 C) ≃ₐ[k] combChart0 C :=
  (Ideal.quotientEquivAlgOfEq k (show combIdeal0 C =
      RingHom.ker ((evU0 C).codRestrict (combChart0 C) (evU0_mem_combChart0 C)).toRingHom by
    ext f
    change evU0 C f = 0 ↔ ((evU0 C).codRestrict (combChart0 C) (evU0_mem_combChart0 C)) f = 0
    constructor <;> intro hf
    · exact Subtype.ext hf
    · exact congrArg Subtype.val hf)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (evU0 C).codRestrict (combChart0 C)
      (evU0_mem_combChart0 C)) fun ⟨g, hg⟩ ↦ by
      obtain ⟨F, hF⟩ := evU0_surjective hr C hg
      exact ⟨F, Subtype.ext hF⟩)

/-- Over an algebraically closed field `k`, canonical `k`-algebra isomorphism
`k[Y₀, …, Y_{r-1}] / combIdeal1 C ≃ₐ[k] combChart1 C`. -/
noncomputable def combQuot1Equiv [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    (MvPolynomial (Fin r) k ⧸ combIdeal1 C) ≃ₐ[k] combChart1 C :=
  (Ideal.quotientEquivAlgOfEq k (show combIdeal1 C =
      RingHom.ker ((evU1 C).codRestrict (combChart1 C) (evU1_mem_combChart1 C)).toRingHom by
    ext f
    change evU1 C f = 0 ↔ ((evU1 C).codRestrict (combChart1 C) (evU1_mem_combChart1 C)) f = 0
    constructor <;> intro hf
    · exact Subtype.ext hf
    · exact congrArg Subtype.val hf)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (evU1 C).codRestrict (combChart1 C)
      (evU1_mem_combChart1 C)) fun ⟨g, hg⟩ ↦ by
      obtain ⟨F, hF⟩ := evU1_surjective hr C hg
      exact ⟨F, Subtype.ext hF⟩)

end ChartSurjectivity

end AlgebraicGeometry
