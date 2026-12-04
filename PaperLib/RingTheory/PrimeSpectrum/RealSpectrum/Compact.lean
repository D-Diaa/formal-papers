module

public import PaperLib.RingTheory.Localization.RationalExtension
public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Topology.ExtremallyDisconnected

import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Compactness, Hausdorffness, and Extremal Disconnectedness of Spectra

This module establishes the fundamental topological separation and compactness theorems for the real
spectrum `PaperLib.RealSpectrum R` and prime spectrum `PrimeSpectrum B`:

1. **Coste--Roy compactness (`PaperLib.RealSpectrum.instCompactSpace`)**: for every commutative ring
   $R$, the real spectrum `PaperLib.RealSpectrum R` equipped with the Harrison topology is compact,
   proved by exhibiting `PaperLib.RealSpectrum R` as the continuous image of a closed (hence
   Tychonoff-compact) subset of `R → Bool`.
2. **Hausdorffness for von Neumann regular rings
   (`PaperLib.PrimeSpectrum.t2Space_of_isVonNeumannRegular`,
   `PaperLib.RealSpectrum.t2Space_of_isVonNeumannRegular`)**: if $B$ is a commutative von Neumann
   regular ring, then both `PrimeSpectrum B` and `PaperLib.RealSpectrum B` are Hausdorff
   (`T2Space`).
3. **Extremal disconnectedness for Baer rings
   (`PaperLib.PrimeSpectrum.extremallyDisconnected_of_isBaer`,
   `PaperLib.PrimeSpectrum.extremallyDisconnected_of_isBaer_of_isVonNeumannRegular`)**: if $B$ is a
   commutative Baer ring, then the closure of any open set $U \subseteq \mathrm{Spec}(B)$ is the
   clopen locus $D(1 - e)$ for an annihilator idempotent $e$, so `PrimeSpectrum B` is extremally
   disconnected; when $B$ is also von Neumann regular, `PrimeSpectrum B` is compact, Hausdorff,
   extremally disconnected, and hence projective (`CompactT2.Projective`).
## Main results

- `PaperLib.RealSpectrum.instCompactSpace`,
  `PaperLib.RealSpectrum.t2Space_of_isVonNeumannRegular`.
- `PaperLib.PrimeSpectrum.t2Space_of_isVonNeumannRegular`,
  `PaperLib.PrimeSpectrum.extremallyDisconnected_of_isBaer`,
  `PaperLib.PrimeSpectrum.extremallyDisconnected_of_isBaer_of_isVonNeumannRegular`,
  `PaperLib.PrimeSpectrum.projective_of_isBaer_of_isVonNeumannRegular`.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-03718-8`.
- M. Coste and M.-F. Roy, *La topologie du spectre réel*, Contemporary Mathematics **8** (1982),
  27–59. DOI: `10.1090/conm/008/653174`.
- F. Borceux and G. Van den Bossche, *Algebra in a Localic Topos with Applications to Ring Theory*,
  Springer, 1983. DOI: `10.1007/bfb0073030`.
- M. Henriksen and M. Jerison, *The space of minimal prime ideals of a commutative ring*,
  Transactions of the American Mathematical Society (1965).
  DOI: `10.1090/s0002-9947-1965-0194880-9`.
-/

public section

open TopologicalSpace Topology

namespace PaperLib

namespace RealSpectrum

/-- Coste--Roy compactness theorem: the real spectrum `RealSpectrum R` of any commutative ring $R$
is compact in the Harrison topology, realized as a continuous surjection from a closed subset of the
Tychonoff product `R → Bool`. -/
instance instCompactSpace (R : Type*) [CommRing R] : CompactSpace (RealSpectrum R) := by
  classical
  let eqTrue (x : R) : Set (R → Bool) := {χ : R → Bool | χ x = true}
  let eqFalse (x : R) : Set (R → Bool) := {χ : R → Bool | χ x = false}
  have heqTrue_closed : ∀ x : R, IsClosed (eqTrue x) := fun x ↦
    isClosed_eq (continuous_apply x) continuous_const
  have heqFalse_closed : ∀ x : R, IsClosed (eqFalse x) := fun x ↦
    isClosed_eq (continuous_apply x) continuous_const
  have heqFalse_open : ∀ x : R, IsOpen (eqFalse x) := fun x ↦ by
    have heq : eqFalse x = (eqTrue x)ᶜ := by
      ext χ; simp [eqFalse, eqTrue]
    rw [heq]
    exact (heqTrue_closed x).isOpen_compl
  let S : Set (R → Bool) :=
    eqTrue 0 ∩ eqTrue 1 ∩ eqFalse (-1) ∩
    (⋂ a : R, ⋂ b : R, eqFalse a ∪ eqFalse b ∪ eqTrue (a + b)) ∩
    (⋂ a : R, ⋂ b : R, eqFalse a ∪ eqFalse b ∪ eqTrue (a * b)) ∩
    (⋂ a : R, eqTrue a ∪ eqTrue (-a)) ∩
    (⋂ a : R, ⋂ b : R, eqFalse (-(a * b)) ∪ eqTrue a ∪ eqTrue b)
  have hS_closed : IsClosed S := by
    refine ((((((heqTrue_closed 0).inter (heqTrue_closed 1)).inter (heqFalse_closed (-1))).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        ((heqFalse_closed a).union (heqFalse_closed b)).union (heqTrue_closed (a + b)))).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        ((heqFalse_closed a).union (heqFalse_closed b)).union (heqTrue_closed (a * b)))).inter
      (isClosed_iInter fun a ↦ (heqTrue_closed a).union (heqTrue_closed (-a)))).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        ((heqFalse_closed (-(a * b))).union (heqTrue_closed a)).union (heqTrue_closed b))
  have hS_compact : IsCompact S := hS_closed.isCompact
  let f : S → RealSpectrum R := fun ⟨χ, hχ⟩ ↦
    let P : Subsemiring R :=
      { carrier := {r : R | χ r = true}
        zero_mem' := hχ.1.1.1.1.1.1
        one_mem' := hχ.1.1.1.1.1.2
        add_mem' := fun {a b} ha hb ↦ by
          have ha_t : χ a = true := ha
          have hb_t : χ b = true := hb
          have h := Set.mem_iInter.mp (Set.mem_iInter.mp hχ.1.1.1.2 a) b
          rcases h with (ha' | hb') | hab
          · change χ a = false at ha'; rw [ha_t] at ha'; contradiction
          · change χ b = false at hb'; rw [hb_t] at hb'; contradiction
          · exact hab
        mul_mem' := fun {a b} ha hb ↦ by
          have ha_t : χ a = true := ha
          have hb_t : χ b = true := hb
          have h := Set.mem_iInter.mp (Set.mem_iInter.mp hχ.1.1.2 a) b
          rcases h with (ha' | hb') | hab
          · change χ a = false at ha'; rw [ha_t] at ha'; contradiction
          · change χ b = false at hb'; rw [hb_t] at hb'; contradiction
          · exact hab }
    have hP_pre : P.IsPreordering :=
      { mem_of_isSquare := by
          rintro _ ⟨a, rfl⟩
          by_cases ha : χ a = true
          · exact P.mul_mem ha ha
          · have hna : χ (-a) = true := (Set.mem_iInter.mp hχ.1.2 a).resolve_left ha
            have ha2 : (-a) * (-a) ∈ P := P.mul_mem hna hna
            simpa [neg_mul_neg] using ha2
        neg_one_notMem := fun hn1 ↦ by
          have h1 : χ (-1) = true := hn1
          have h2 : χ (-1) = false := hχ.1.1.1.1.2
          rw [h1] at h2; contradiction }
    have hP_ord : P.IsOrdering :=
      (Subsemiring.IsPreordering.isOrdering_iff hP_pre).mpr fun a b hab ↦ by
        have h := Set.mem_iInter.mp (Set.mem_iInter.mp hχ.2 a) b
        rcases h with (h_ab | ha) | hb
        · have hab' : χ (-(a * b)) = true := hab
          change χ (-(a * b)) = false at h_ab
          rw [hab'] at h_ab; contradiction
        · exact Or.inl ha
        · exact Or.inr hb
    ⟨P, hP_ord⟩
  have hf_cont : Continuous f := by
    rw [instTopologicalSpace_eq_generateFrom]
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨r, rfl⟩
    have hpre : f ⁻¹' posLocus r = Subtype.val ⁻¹' eqFalse (-r) := by
      ext ⟨χ, hχ⟩
      simp [f, eqFalse]
    rw [hpre]
    exact (heqFalse_open (-r)).preimage continuous_subtype_val
  have hf_surj : Function.Surjective f := by
    intro α
    let χ : R → Bool := fun r ↦ decide (r ∈ α)
    have hχS : χ ∈ S := by
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact decide_eq_true (zero_mem α)
      · exact decide_eq_true (one_mem α)
      · exact decide_eq_false α.neg_one_notMem
      · rw [Set.mem_iInter]; intro a; rw [Set.mem_iInter]; intro b
        by_cases ha : a ∈ α
        · by_cases hb : b ∈ α
          · exact Or.inr (decide_eq_true (add_mem ha hb))
          · exact Or.inl (Or.inr (decide_eq_false hb))
        · exact Or.inl (Or.inl (decide_eq_false ha))
      · rw [Set.mem_iInter]; intro a; rw [Set.mem_iInter]; intro b
        by_cases ha : a ∈ α
        · by_cases hb : b ∈ α
          · exact Or.inr (decide_eq_true (mul_mem ha hb))
          · exact Or.inl (Or.inr (decide_eq_false hb))
        · exact Or.inl (Or.inl (decide_eq_false ha))
      · rw [Set.mem_iInter]; intro a
        rcases α.mem_or_neg_mem a with ha | hna
        · exact Or.inl (decide_eq_true ha)
        · exact Or.inr (decide_eq_true hna)
      · rw [Set.mem_iInter]; intro a; rw [Set.mem_iInter]; intro b
        by_cases hab : -(a * b) ∈ α
        · rcases α.mem_or_neg_mem a with ha | _
          · exact Or.inl (Or.inr (decide_eq_true ha))
          · rcases α.mem_or_mem_of_neg_mul_mem hab with ha' | hb'
            · exact Or.inl (Or.inr (decide_eq_true ha'))
            · exact Or.inr (decide_eq_true hb')
        · exact Or.inl (Or.inl (decide_eq_false hab))
    refine ⟨⟨χ, hχS⟩, ?_⟩
    ext r
    change decide (r ∈ α) = true ↔ r ∈ α
    simp
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  exact hf_surj.compactSpace hf_cont

end RealSpectrum

namespace PrimeSpectrum

/-- Any commutative von Neumann regular ring has Hausdorff (`T2Space`) prime spectrum
$\mathrm{Spec}\; B$. -/
theorem t2Space_of_isVonNeumannRegular {B : Type*} [CommRing B]
    (hvnr : Ring.IsVonNeumannRegular B) : T2Space (_root_.PrimeSpectrum B) := by
  refine ⟨fun {p₁ p₂} hne ↦ ?_⟩
  have hnot_le : ¬ (p₁.asIdeal ≤ p₂.asIdeal) := by
    intro hle
    have hdim : Ring.KrullDimLE 0 B :=
      (((Ring.isVonNeumannRegular_comm_tfae B).out 1 3 rfl rfl).mp hvnr).2
    have hp₁_max : p₁.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime p₁.asIdeal
    exact hne (_root_.PrimeSpectrum.ext (hp₁_max.eq_of_le p₂.isPrime.ne_top hle))
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨a, ha₁, ha₂⟩ := hnot_le
  obtain ⟨r, hr⟩ := hvnr.exists_mul_self a
  let e : B := a * r
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem]; dsimp [e]
    calc a * r * (a * r) = (a * r * a) * r := by ring
      _ = a * r := by rw [hr]
  have he₁ : e ∈ p₁.asIdeal := p₁.asIdeal.mul_mem_right r ha₁
  have he₂ : e ∉ p₂.asIdeal := by
    intro hm
    have : a = a * e := by dsimp [e]; linear_combination -hr
    exact ha₂ (this ▸ p₂.asIdeal.mul_mem_left a hm)
  refine ⟨_root_.PrimeSpectrum.basicOpen (1 - e), _root_.PrimeSpectrum.basicOpen e,
    (_root_.PrimeSpectrum.basicOpen (1 - e)).isOpen,
    (_root_.PrimeSpectrum.basicOpen e).isOpen, ?_, he₂, ?_⟩
  · change 1 - e ∉ p₁.asIdeal
    intro hm
    exact p₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p₁.asIdeal
      (by simpa using p₁.asIdeal.add_mem he₁ hm) isUnit_one)
  · rw [Set.disjoint_iff_inter_eq_empty]
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, _root_.PrimeSpectrum.mem_basicOpen,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1e heq
    have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
    exact (q.isPrime.mem_or_mem (h0 ▸ q.asIdeal.zero_mem)).elim h1e heq

/-- Any commutative Baer ring $B$ has extremally disconnected prime spectrum
$\mathrm{Spec}\; B$. -/
theorem extremallyDisconnected_of_isBaer {B : Type*} [CommRing B] [CommRing.IsBaer B] :
    ExtremallyDisconnected (_root_.PrimeSpectrum B) := by
  have : IsReduced B := CommRing.IsBaer.isReduced
  refine ⟨fun U hU ↦ ?_⟩
  let S : Set B :=
    {a : B | (_root_.PrimeSpectrum.basicOpen a : Set (_root_.PrimeSpectrum B)) ⊆ U}
  obtain ⟨e, he_idem, he_char⟩ := CommRing.isBaer_iff.mp inferInstance S
  have hcl :
      closure U = (_root_.PrimeSpectrum.basicOpen (1 - e) : Set (_root_.PrimeSpectrum B)) := by
    have h1e_closed :
        IsClosed (_root_.PrimeSpectrum.basicOpen (1 - e) : Set (_root_.PrimeSpectrum B)) := by
      have heq :
          (_root_.PrimeSpectrum.basicOpen (1 - e) : Set (_root_.PrimeSpectrum B)) =
            _root_.PrimeSpectrum.zeroLocus ({e} : Set B) := by
        ext p
        rw [SetLike.mem_coe, _root_.PrimeSpectrum.mem_basicOpen,
          _root_.PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
        constructor
        · intro h1e
          have h0 : e * (1 - e) = 0 := by
            rw [mul_sub, mul_one, he_idem.eq, sub_self]
          exact (p.isPrime.mem_or_mem (h0 ▸ p.asIdeal.zero_mem)).resolve_right h1e
        · intro hep h1e
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
            (by simpa using p.asIdeal.add_mem hep h1e) isUnit_one)
      rw [heq]
      exact _root_.PrimeSpectrum.isClosed_zeroLocus _
    refine le_antisymm ?_ ?_
    · refine closure_minimal (fun p hpU ↦ ?_) h1e_closed
      obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ :=
        _root_.PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hU
      have haS : a ∈ S := haU
      have hae : e * a = 0 := (he_char e).mpr he_idem.eq a haS
      rw [SetLike.mem_coe, _root_.PrimeSpectrum.mem_basicOpen] at hpa ⊢
      intro h1ep
      have ha1e : a ∈ p.asIdeal := by
        have : a = a * (1 - e) + e * a := by ring
        rw [this, hae, add_zero]
        exact p.asIdeal.mul_mem_left a h1ep
      exact hpa ha1e
    · intro p h1ep
      rw [mem_closure_iff]
      intro V hV hpV
      obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ :=
        _root_.PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpV hV
      rw [SetLike.mem_coe, _root_.PrimeSpectrum.mem_basicOpen] at h1ep hpb
      have hb1e_ne : b * (1 - e) ≠ 0 := by
        intro h0
        exact (p.isPrime.mem_or_mem (h0 ▸ p.asIdeal.zero_mem)).elim hpb h1ep
      have hnot_sub : ¬ (∀ s ∈ S, (b * (1 - e)) * s = 0) := by
        intro hall
        have := (he_char (b * (1 - e))).mp hall
        have hmul0 : (b * (1 - e)) * e = 0 := by
          calc (b * (1 - e)) * e = b * (e - e * e) := by ring
            _ = 0 := by rw [he_idem.eq, sub_self, mul_zero]
        rw [hmul0] at this
        exact hb1e_ne this.symm
      push Not at hnot_sub
      obtain ⟨s, hsS, hbs⟩ := hnot_sub
      have hne_nil : b * (1 - e) * s ∉ nilradical B := fun hn ↦ hbs (IsReduced.eq_zero _ hn)
      rw [nilradical_eq_sInf, Ideal.mem_sInf] at hne_nil
      push Not at hne_nil
      obtain ⟨qI, hqI, hmem⟩ := hne_nil
      let q : _root_.PrimeSpectrum B := ⟨qI, hqI⟩
      have hqs : q ∈ (_root_.PrimeSpectrum.basicOpen s : Set (_root_.PrimeSpectrum B)) :=
        fun hsq ↦ hmem (qI.mul_mem_left _ hsq)
      have hqb : q ∈ (_root_.PrimeSpectrum.basicOpen b : Set (_root_.PrimeSpectrum B)) :=
        fun hbq ↦ hmem (qI.mul_mem_right _ (qI.mul_mem_right _ hbq))
      exact ⟨q, hbV hqb, hsS hqs⟩
  rw [hcl]
  exact (_root_.PrimeSpectrum.basicOpen (1 - e)).isOpen

/-- If $B$ is a Baer von Neumann regular commutative ring, then $\mathrm{Spec}\; B$ is
extremally disconnected (`ExtremallyDisconnected`). -/
theorem extremallyDisconnected_of_isBaer_of_isVonNeumannRegular {B : Type*} [CommRing B]
    [CommRing.IsBaer B] (_hvnr : Ring.IsVonNeumannRegular B) :
    ExtremallyDisconnected (_root_.PrimeSpectrum B) :=
  extremallyDisconnected_of_isBaer

/-- If $B$ is a Baer von Neumann regular commutative ring, then $\mathrm{Spec}\; B$ is projective
in the category of compact Hausdorff spaces (`CompactT2.Projective`). -/
theorem projective_of_isBaer_of_isVonNeumannRegular {B : Type*} [CommRing B]
    [CommRing.IsBaer B] (hvnr : Ring.IsVonNeumannRegular B) :
    CompactT2.Projective (_root_.PrimeSpectrum B) :=
  @CompactT2.ExtremallyDisconnected.projective (_root_.PrimeSpectrum B) _
    (extremallyDisconnected_of_isBaer (B := B)) _ (t2Space_of_isVonNeumannRegular hvnr)

end PrimeSpectrum

namespace RealSpectrum

/-- For any commutative von Neumann regular ring $B$, the real spectrum $\mathrm{Sper}\; B$ is
Hausdorff (`T2Space`). -/
theorem t2Space_of_isVonNeumannRegular {B : Type*} [CommRing B]
    (hvnr : Ring.IsVonNeumannRegular B) : T2Space (RealSpectrum B) := by
  have hT2Spec := PrimeSpectrum.t2Space_of_isVonNeumannRegular hvnr
  refine ⟨fun {α β} hne ↦ ?_⟩
  by_cases hsupp : α.support = β.support
  · have hnot : ¬ (α ≤ β) := by
      intro hle
      refine hne (le_antisymm hle ?_)
      intro b hbβ
      by_contra hbα
      have hnb : -b ∈ α := (α.mem_or_neg_mem b).resolve_left hbα
      have hnb_β : -b ∈ β := hle hnb
      have hb_supp : b ∈ β.supportIdeal := mem_supportIdeal_iff.mpr ⟨hbβ, hnb_β⟩
      have hb_α : b ∈ α.supportIdeal := by
        rw [← asIdeal_support, hsupp, asIdeal_support]
        exact hb_supp
      exact hbα (α.supportIdeal_subset hb_α)
    rw [le_def, Set.not_subset] at hnot
    obtain ⟨b, hbα, hbβ⟩ := hnot
    have hb_not_supp : b ∉ α.supportIdeal := by
      intro hbs
      exact hbβ (by
        have h : b ∈ β.supportIdeal := by
          rw [← asIdeal_support, ← hsupp, asIdeal_support]
          exact hbs
        exact β.supportIdeal_subset h)
    have hnb_β : -b ∈ β ∧ b ∉ β.supportIdeal := notMem_iff.mp hbβ
    refine ⟨posLocus b, posLocus (-b), isOpen_posLocus b, isOpen_posLocus (-b), ?_, ?_, ?_⟩
    · rw [mem_posLocus_iff_mem_and_notMem_supportIdeal]; exact ⟨hbα, hb_not_supp⟩
    · rw [mem_posLocus_iff_mem_and_notMem_supportIdeal]
      exact ⟨hnb_β.1, fun hm ↦ hnb_β.2 ((Ideal.neg_mem_iff _).mp hm)⟩
    · exact disjoint_posLocus_neg b
  · obtain ⟨U, V, hU, hV, hαU, hβV, hUV⟩ := hT2Spec.t2 hsupp
    refine ⟨support ⁻¹' U, support ⁻¹' V,
      hU.preimage continuous_support, hV.preimage continuous_support, hαU, hβV, hUV.preimage _⟩

end RealSpectrum

end PaperLib
