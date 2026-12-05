module

public import PaperLib.LinearAlgebra.QuantumInformation.CircuitComplexity

/-!
# Barenco Multi-Controlled Decompositions and Controlled Circuit Lifting

This module develops Barenco et al. (1995) Lemma 7.2 borrowable-ancilla V-chain decompositions,
Lemma 7.3 single-ancilla decompositions of multi-controlled-$X$ and multi-controlled-$Z$ gates,
and controlled lifting of classical elementary circuits on `QubitSpace n`.

## Main declarations

- `QuantumInformation.barencoHalfVChain`, `QuantumInformation.barencoVChain`,
  `QuantumInformation.barencoVChain_countToffoli_le`,
  `QuantumInformation.barencoVChain_elemCircuitIsClassical`,
  `QuantumInformation.barencoVChain_elemCircuitEquiv`,
  `QuantumInformation.barencoVChain_ancilla_invariant`,
  `QuantumInformation.barencoVChain_elemCircuitUnitary`.
- `QuantumInformation.barencoTwoOrVChain`, `QuantumInformation.barencoSingleAncilla`,
  `QuantumInformation.barencoSingleAncilla_countToffoli_le`,
  `QuantumInformation.barencoSingleAncilla_countCX_le`,
  `QuantumInformation.barencoSingleAncilla_elemCircuitUnitary`.
- `QuantumInformation.mczCircuit`, `QuantumInformation.mczCircuit_countH_le`,
  `QuantumInformation.mczCircuit_countZ_le`, `QuantumInformation.mczCircuit_countX`,
  `QuantumInformation.mczCircuit_countCX_le`, `QuantumInformation.mczCircuit_countToffoli_le`,
  `QuantumInformation.mczCircuit_elemCircuitUnitary`.
- `QuantumInformation.ctrlLiftGate`, `QuantumInformation.ctrlLiftCircuitWith`,
  `QuantumInformation.ctrlLiftCircuit`, `QuantumInformation.ctrlLiftCircuit_length_le`,
  `QuantumInformation.ctrlLiftGate_elemCircuitDepth_le`,
  `QuantumInformation.ctrlLiftCircuit_elemCircuitDepth_le`,
  `QuantumInformation.ctrlLiftCircuitWith_elemCircuitEquiv`,
  `QuantumInformation.ctrlLiftCircuit_elemCircuitEquiv`,
  `QuantumInformation.ctrlLiftCircuit_ket`, `QuantumInformation.ctrlLiftCircuit_apply`.

## References

- A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. A. Smolin, and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A **52**
  (1995), 3457–3467.
-/

public section

namespace QuantumInformation

section BarencoAndControlledLift

/-- Recursive half V-chain of Toffoli gates computing the parity-masked conjunction of `r` and
`cs` into `t` using ancillas `ancs`. -/
def barencoHalfVChain {n : ℕ} (r : Fin n) :
    List (Fin n) → List (Fin n) → Fin n → List (ElementaryGate n)
  | [c], [], t => if h : c ≠ t ∧ r ≠ t then [.toffoli c r t h.1 h.2] else []
  | c :: cs, a :: ancs, t =>
    if h : c ≠ a ∧ r ≠ a then
      [.toffoli c r a h.1 h.2] ++ barencoHalfVChain a cs ancs t ++ [.toffoli c r a h.1 h.2]
    else []
  | _, _, _ => []

lemma barencoHalfVChain_def {n : ℕ} (r : Fin n) (cs ancs : List (Fin n)) (t : Fin n) :
    barencoHalfVChain r cs ancs t = match cs, ancs with
      | [c], [] => if h : c ≠ t ∧ r ≠ t then [.toffoli c r t h.1 h.2] else []
      | c :: cs, a :: ancs =>
        if h : c ≠ a ∧ r ≠ a then
          [.toffoli c r a h.1 h.2] ++ barencoHalfVChain a cs ancs t ++ [.toffoli c r a h.1 h.2]
        else []
      | _, _ => [] := by
  cases cs with
  | nil => rfl
  | cons c cs' => cases cs' <;> cases ancs <;> rfl

lemma barencoHalfVChain_counts {n : ℕ} (r : Fin n) (cs ancs : List (Fin n)) (t : Fin n) :
    elemCountH (barencoHalfVChain r cs ancs t) = 0 ∧
      elemCountZ (barencoHalfVChain r cs ancs t) = 0 ∧
      elemCountX (barencoHalfVChain r cs ancs t) = 0 ∧
      elemCountCX (barencoHalfVChain r cs ancs t) = 0 ∧
      elemCountToffoli (barencoHalfVChain r cs ancs t) ≤ 2 * ancs.length + 1 := by
  match cs, ancs with
  | [c], [] => rw [barencoHalfVChain]; split_ifs <;> simp
  | c :: cs, a :: ancs =>
    obtain ⟨hH, hZ, hX, hCX, hT⟩ := barencoHalfVChain_counts a cs ancs t
    rw [barencoHalfVChain]; split_ifs <;> simp [hH, hZ, hX, hCX]; omega
  | [], _ | _ :: _ :: _, [] => simp [barencoHalfVChain]

private def cascadeBool {n : ℕ} (x : Fin n → Bool) (r : Fin n) :
    List (Fin n) → List (Fin n) → Bool
  | [_], [] => x r
  | c :: cs, a :: ancs =>
    cascadeBool (Function.update x a (xor (x a) (x c && x r))) a cs ancs
  | _, _ => false

private lemma cascadeBool_eq_of_eqOn {n : ℕ} {x y : Fin n → Bool} {r : Fin n}
    {cs ancs : List (Fin n)} (hr : x r = y r) (hcs : ∀ c ∈ cs, x c = y c)
    (hancs : ∀ a ∈ ancs, x a = y a) :
    cascadeBool x r cs ancs = cascadeBool y r cs ancs := by
  match cs, ancs with
  | [_], [] => simp [cascadeBool, hr]
  | c :: cs, a :: ancs =>
    rw [cascadeBool, cascadeBool]
    refine cascadeBool_eq_of_eqOn ?_ ?_ ?_
    · simp [hancs a List.mem_cons_self, hcs c List.mem_cons_self, hr]
    · intro c' hc'; by_cases hca : c' = a
      · simp [hca, hancs a List.mem_cons_self, hcs c List.mem_cons_self, hr]
      · simp [Function.update_of_ne hca, hcs c' (List.mem_cons_of_mem c hc')]
    · intro a' ha'; by_cases haa : a' = a
      · simp [haa, hancs a List.mem_cons_self, hcs c List.mem_cons_self, hr]
      · simp [Function.update_of_ne haa, hancs a' (List.mem_cons_of_mem a ha')]
  | [], _ | _ :: _ :: _, [] => rfl

private lemma toffoli_equiv_update {n : ℕ} (c r a : Fin n) (hc : c ≠ a) (hr : r ≠ a)
    (z : Fin n → Bool) :
    elemGateEquiv (.toffoli c r a hc hr) z =
      Function.update z a (xor (z a) (z c && z r)) := by
  ext q; by_cases hqa : q = a
  · rw [hqa, elemGateEquiv_toffoli, Function.update_self]
    cases z c && z r
    · simp
    · simp [bitFlip_same]
  · by_cases hcr : z c = true ∧ z r = true
    · simp [hcr, bitFlip_ne z hqa, Function.update_of_ne hqa]
    · simp [hcr, Function.update_of_ne hqa]

private lemma barencoHalfVChain_equiv {n : ℕ} (r : Fin n) (cs ancs : List (Fin n)) (t : Fin n)
    (hlen : cs.length = ancs.length + 1) (hnodup : ancs.Nodup) (hr_ancs : r ∉ ancs)
    (ht_cs : t ∉ cs) (ht_ancs : t ∉ ancs) (hrt : r ≠ t) (hdisj : ∀ c ∈ cs, c ∉ ancs)
    (x : Fin n → Bool) :
    elemCircuitEquiv (barencoHalfVChain r cs ancs t) x =
      Function.update x t (xor (x t) (x (cs.getLast (by
        intro h; rw [h] at hlen; simp at hlen)) && cascadeBool x r cs ancs)) := by
  match cs, ancs with
  | [c], [] =>
    have hct : c ≠ t := fun h ↦ ht_cs (by simp [h])
    rw [barencoHalfVChain]; split_ifs with hpair
    · simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl,
        toffoli_equiv_update, List.getLast_singleton, cascadeBool]
    · exact absurd ⟨hct, hrt⟩ hpair
  | c :: cs, a :: ancs =>
    have hca : c ≠ a := fun h ↦ hdisj c List.mem_cons_self (by simp [h])
    have hra : r ≠ a := fun h ↦ hr_ancs (by simp [h])
    have hcs_ne : cs ≠ [] := by simp at hlen; intro h; simp [h] at hlen
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have ha_ancs := (List.nodup_cons.mp hnodup).1
    have ht_cs' : t ∉ cs := fun h ↦ ht_cs (List.mem_cons_of_mem c h)
    have ht_ancs' : t ∉ ancs := fun h ↦ ht_ancs (List.mem_cons_of_mem a h)
    have hat : a ≠ t := fun h ↦ ht_ancs (by simp [h])
    have hdisj' : ∀ c' ∈ cs, c' ∉ ancs :=
      fun c' hc' h' ↦ hdisj c' (List.mem_cons_of_mem c hc') (List.mem_cons_of_mem a h')
    let x₁ := Function.update x a (xor (x a) (x c && x r))
    have ih := barencoHalfVChain_equiv a cs ancs t (by simp at hlen; omega) hnodup'
      ha_ancs ht_cs' ht_ancs' hat hdisj' x₁
    have hlast : (c :: cs).getLast (by simp) = cs.getLast hcs_ne := List.getLast_cons hcs_ne
    have hlast_ne : cs.getLast hcs_ne ≠ a := fun h ↦
      hdisj _ (List.mem_cons_of_mem c (List.getLast_mem hcs_ne)) (by simp [h])
    rw [barencoHalfVChain]; split_ifs with hpair
    swap; · exact absurd ⟨hca, hra⟩ hpair
    simp only [elemCircuitEquiv_append, elemCircuitEquiv_cons, elemCircuitEquiv_nil,
      Equiv.trans_refl, Equiv.trans_apply]
    rw [toffoli_equiv_update c r a hca hra x, ih, toffoli_equiv_update]
    set y := Function.update x₁ t
      (xor (x₁ t) (x₁ (cs.getLast hcs_ne) && cascadeBool x₁ a cs ancs))
    have hyc : y c = x c := by
      dsimp only [y, x₁]
      rw [Function.update_of_ne (fun h ↦ ht_cs (by simp [h])), Function.update_of_ne hca]
    have hyr : y r = x r := by
      dsimp only [y, x₁]; rw [Function.update_of_ne hrt, Function.update_of_ne hra]
    have hya : y a = x₁ a := Function.update_of_ne hat _ _
    rw [hyc, hyr, hya]
    ext q; by_cases hqt : q = t
    · rw [hqt]; simp [y, x₁, hat.symm, Function.update_of_ne hlast_ne, hlast, cascadeBool]
    · by_cases hqa : q = a
      · rw [hqa]; simp only [Function.update_self, y, Function.update_of_ne hat, x₁]
        cases x a <;> cases x c && x r <;> simp
      · simp [y, x₁, Function.update_of_ne hqa, Function.update_of_ne hqt]
  | [], _ | _ :: _ :: _, [] => simp at hlen

private lemma cascadeBool_bitFlip_xor {n : ℕ} (r : Fin n) (cs ancs : List (Fin n))
    (hlen : cs.length = ancs.length + 1) (hnodup : ancs.Nodup) (hr_ancs : r ∉ ancs)
    (hr_cs : r ∉ cs) (hdisj : ∀ c ∈ cs, c ∉ ancs) (x : Fin n → Bool) :
    xor (cascadeBool (bitFlip r x) r cs ancs) (cascadeBool x r cs ancs) =
      decide (∀ c ∈ cs.take ancs.length, x c = true) := by
  match cs, ancs with
  | [c], [] => simp [cascadeBool]
  | c :: cs, a :: ancs =>
    have hca : c ≠ a := fun h ↦ hdisj c List.mem_cons_self (by simp [h])
    have hra : r ≠ a := fun h ↦ hr_ancs (by simp [h])
    have hrc : r ≠ c := fun h ↦ hr_cs (by simp [h])
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have ha_ancs := (List.nodup_cons.mp hnodup).1
    have ha_cs : a ∉ cs := fun h ↦ hdisj a (List.mem_cons_of_mem c h) (by simp)
    have hdisj' : ∀ c' ∈ cs, c' ∉ ancs :=
      fun c' hc' h' ↦ hdisj c' (List.mem_cons_of_mem c hc') (List.mem_cons_of_mem a h')
    simp only [cascadeBool, bitFlip_ne x hrc.symm, bitFlip_same, bitFlip_ne x hra.symm]
    let x₁ := Function.update x a (xor (x a) (x c && x r))
    have hc_ne : ∀ c' ∈ cs, c' ≠ a := fun c' hc' h ↦ ha_cs (h ▸ hc')
    have heq_f : ∀ (_ : x c = false),
        cascadeBool (Function.update (bitFlip r x) a (xor (x a) (false && !(x r)))) a cs ancs =
          cascadeBool x a cs ancs := fun _ ↦
      cascadeBool_eq_of_eqOn (by simp)
        (fun c' hc' ↦ by
          have hrc' : c' ≠ r := fun h ↦ hr_cs (List.mem_cons_of_mem c (h ▸ hc'))
          simp [Function.update_of_ne (hc_ne c' hc'), bitFlip_ne x hrc'])
        (fun a' ha' ↦ by
          have haa' : a' ≠ a := fun h ↦ ha_ancs (h ▸ ha')
          have hra' : a' ≠ r := fun h ↦ hr_ancs (List.mem_cons_of_mem a (h ▸ ha'))
          simp [Function.update_of_ne haa', bitFlip_ne x hra'])
    have heq_t : ∀ (_ : x c = true),
        cascadeBool (Function.update (bitFlip r x) a (xor (x a) (true && !(x r)))) a cs ancs =
          cascadeBool (bitFlip a x₁) a cs ancs := fun hct ↦
      cascadeBool_eq_of_eqOn (by simp [x₁, hct])
        (fun c' hc' ↦ by
          have hrc' : c' ≠ r := fun h ↦ hr_cs (List.mem_cons_of_mem c (h ▸ hc'))
          simp [x₁, bitFlip_ne _ (hc_ne c' hc'), Function.update_of_ne (hc_ne c' hc'),
            bitFlip_ne x hrc'])
        (fun a' ha' ↦ by
          have haa' : a' ≠ a := fun h ↦ ha_ancs (h ▸ ha')
          have hra' : a' ≠ r := fun h ↦ hr_ancs (List.mem_cons_of_mem a (h ▸ ha'))
          simp [x₁, bitFlip_ne _ haa', Function.update_of_ne haa', bitFlip_ne x hra'])
    cases hxc : x c
    · rw [heq_f hxc]; simp [hxc]
    · rw [heq_t hxc]
      have hx1_eq : Function.update x a (xor (x a) (true && x r)) = x₁ := by simp [x₁, hxc]
      rw [hx1_eq, cascadeBool_bitFlip_xor a cs ancs (by simp at hlen; omega) hnodup' ha_ancs
        ha_cs hdisj' x₁]
      have hagree : ∀ c' ∈ cs.take ancs.length, x₁ c' = x c' := fun c' hc' ↦
        Function.update_of_ne (hc_ne c' (List.mem_of_mem_take hc')) _ _
      have hiff : (∀ c' ∈ cs.take ancs.length, x₁ c' = true) ↔
          (∀ c' ∈ cs.take ancs.length, x c' = true) :=
        ⟨fun h c' hc' ↦ hagree c' hc' ▸ h c' hc', fun h c' hc' ↦ (hagree c' hc').symm ▸ h c' hc'⟩
      simp [hiff, hxc]
  | [], _ | _ :: _ :: _, [] => simp at hlen

/-- Barenco et al. (1995) V-chain circuit realizing multi-controlled-$X$ on `cs` targeting `t` with
`ancs.length = cs.length - 2` borrowable ancillas using only Toffoli gates. -/
def barencoVChain {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ancs : List (Fin n)) :
    List (ElementaryGate n) :=
  match cs, ancs with
  | c₀ :: c₁ :: cs', a₀ :: ancs' =>
    if h : c₀ ≠ a₀ ∧ c₁ ≠ a₀ then
      let g₀ : ElementaryGate n := .toffoli c₀ c₁ a₀ h.1 h.2
      let half := barencoHalfVChain a₀ cs' ancs' t
      [g₀] ++ half ++ [g₀] ++ half
    else []
  | _, _ => []

lemma barencoVChain_def {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ancs : List (Fin n)) :
    barencoVChain cs t ancs = match cs, ancs with
      | c₀ :: c₁ :: cs', a₀ :: ancs' =>
        if h : c₀ ≠ a₀ ∧ c₁ ≠ a₀ then
          let g₀ : ElementaryGate n := .toffoli c₀ c₁ a₀ h.1 h.2
          let half := barencoHalfVChain a₀ cs' ancs' t
          [g₀] ++ half ++ [g₀] ++ half
        else []
      | _, _ => [] := by rfl

lemma barencoVChain_counts {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ancs : List (Fin n)) :
    elemCountH (barencoVChain cs t ancs) = 0 ∧ elemCountZ (barencoVChain cs t ancs) = 0 ∧
      elemCountX (barencoVChain cs t ancs) = 0 ∧ elemCountCX (barencoVChain cs t ancs) = 0 ∧
      elemCountToffoli (barencoVChain cs t ancs) ≤ 4 * ancs.length := by
  match cs, ancs with
  | c₀ :: c₁ :: cs', a₀ :: ancs' =>
    obtain ⟨hH, hZ, hX, hCX, hT⟩ := barencoHalfVChain_counts a₀ cs' ancs' t
    rw [barencoVChain]; split_ifs <;> simp [hH, hZ, hX, hCX]; omega
  | [], _ | [_], _ | _ :: _ :: _, [] => simp [barencoVChain]

/-- Toffoli count bound for `barencoVChain`: at most $4(|cs| - 2)$ Toffoli gates. -/
theorem barencoVChain_countToffoli_le {n : ℕ} {cs : List (Fin n)} {t : Fin n}
    {ancs : List (Fin n)} (hancs : ancs.length = cs.length - 2) :
    elemCountToffoli (barencoVChain cs t ancs) ≤ 4 * (cs.length - 2) := by
  rw [← hancs]; exact (barencoVChain_counts cs t ancs).2.2.2.2

/-- Every gate in `barencoVChain` is classical (pure Toffoli). -/
theorem barencoVChain_elemCircuitIsClassical {n : ℕ} (cs : List (Fin n)) (t : Fin n)
    (ancs : List (Fin n)) : elemCircuitIsClassical (barencoVChain cs t ancs) := by
  obtain ⟨hH, hZ, _⟩ := barencoVChain_counts cs t ancs
  exact (elemCircuitIsClassical_iff_countH_countZ _).mpr ⟨hH, hZ⟩

private lemma bool_xor_and_xor (a b c d : Bool) :
    xor (xor a (b && c)) (b && d) = xor a (b && xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Classical bitstring permutation realized by `barencoVChain`. -/
theorem barencoVChain_elemCircuitEquiv {n : ℕ} {cs : List (Fin n)} {t : Fin n}
    {ancs : List (Fin n)} (hcs_len : 3 ≤ cs.length) (hancs_len : ancs.length = cs.length - 2)
    (hancs_nodup : ancs.Nodup) (ht_cs : t ∉ cs) (ht_ancs : t ∉ ancs)
    (hdisj : ∀ c ∈ cs, c ∉ ancs) (x : Fin n → Bool) :
    elemCircuitEquiv (barencoVChain cs t ancs) x =
      if ∀ c ∈ cs, x c = true then bitFlip t x else x := by
  match cs, ancs with
  | c₀ :: c₁ :: cs', a₀ :: ancs' =>
    have hc0a : c₀ ≠ a₀ := fun h ↦ hdisj c₀ List.mem_cons_self (by simp [h])
    have hc1a : c₁ ≠ a₀ := fun h ↦ hdisj c₁ (by simp) (by simp [h])
    have hcs'_len : cs'.length = ancs'.length + 1 := by simp at hcs_len hancs_len; omega
    have hcs'_ne : cs' ≠ [] := by intro h; simp [h] at hcs'_len
    have ha0_ancs' := (List.nodup_cons.mp hancs_nodup).1
    have hancs'_nodup := (List.nodup_cons.mp hancs_nodup).2
    have ht_cs' : t ∉ cs' := fun h ↦ ht_cs (by simp [h])
    have ha0t : a₀ ≠ t := fun h ↦ ht_ancs (by simp [h])
    have ht_ancs' : t ∉ ancs' := fun h ↦ ht_ancs (List.mem_cons_of_mem a₀ h)
    have hdisj' : ∀ c ∈ cs', c ∉ ancs' :=
      fun c hc h ↦ hdisj c (by simp [hc]) (List.mem_cons_of_mem a₀ h)
    have ha0_cs' : a₀ ∉ cs' := fun h ↦ hdisj a₀ (by simp [h]) List.mem_cons_self
    have hc0t : c₀ ≠ t := fun h ↦ ht_cs (by simp [h])
    have hc1t : c₁ ≠ t := fun h ↦ ht_cs (by simp [h])
    have hlast_ne_a0 : cs'.getLast hcs'_ne ≠ a₀ := fun h ↦ ha0_cs' (h ▸ List.getLast_mem hcs'_ne)
    have hlast_ne_t : cs'.getLast hcs'_ne ≠ t := fun h ↦ ht_cs' (h ▸ List.getLast_mem hcs'_ne)
    rw [barencoVChain, dite_eq_left ⟨hc0a, hc1a⟩]
    simp only [elemCircuitEquiv_append, elemCircuitEquiv_cons, elemCircuitEquiv_nil,
      Equiv.trans_refl, Equiv.trans_apply]
    rw [toffoli_equiv_update c₀ c₁ a₀ hc0a hc1a x]
    set x₁ := Function.update x a₀ (xor (x a₀) (x c₀ && x c₁))
    have hhalf1 := barencoHalfVChain_equiv a₀ cs' ancs' t hcs'_len hancs'_nodup ha0_ancs' ht_cs'
      ht_ancs' ha0t hdisj' x₁
    set y₁ := Function.update x₁ t (xor (x₁ t) (x₁ (cs'.getLast hcs'_ne) &&
      cascadeBool x₁ a₀ cs' ancs'))
    have hy2 : Function.update y₁ a₀ (xor (y₁ a₀) (y₁ c₀ && y₁ c₁)) =
        Function.update x t (y₁ t) := by
      have hc0 : y₁ c₀ = x c₀ := by
        dsimp only [y₁, x₁]; rw [Function.update_of_ne hc0t, Function.update_of_ne hc0a]
      have hc1 : y₁ c₁ = x c₁ := by
        dsimp only [y₁, x₁]; rw [Function.update_of_ne hc1t, Function.update_of_ne hc1a]
      have ha0 : y₁ a₀ = x₁ a₀ := Function.update_of_ne ha0t _ _
      rw [hc0, hc1, ha0]
      ext q; by_cases hqt : q = t
      · rw [hqt]; simp [ha0t.symm]
      · by_cases hqa : q = a₀
        · rw [hqa]; simp only [Function.update_self, Function.update_of_ne ha0t, x₁]
          cases x a₀ <;> cases x c₀ && x c₁ <;> simp
        · simp [y₁, x₁, Function.update_of_ne hqa, Function.update_of_ne hqt]
    rw [hhalf1, toffoli_equiv_update c₀ c₁ a₀ hc0a hc1a y₁, hy2]
    have hhalf2 := barencoHalfVChain_equiv a₀ cs' ancs' t hcs'_len hancs'_nodup ha0_ancs' ht_cs'
      ht_ancs' ha0t hdisj' (Function.update x t (y₁ t))
    rw [hhalf2]
    have hcas2 : cascadeBool (Function.update x t (y₁ t)) a₀ cs' ancs' =
        cascadeBool x a₀ cs' ancs' :=
      cascadeBool_eq_of_eqOn (Function.update_of_ne ha0t _ _)
        (fun c hc ↦ Function.update_of_ne (fun h ↦ ht_cs' (by rwa [← h])) _ _)
        (fun a ha ↦ Function.update_of_ne (fun h ↦ ht_ancs' (by rwa [← h])) _ _)
    have hx1_last : x₁ (cs'.getLast hcs'_ne) = x (cs'.getLast hcs'_ne) :=
      Function.update_of_ne hlast_ne_a0 _ _
    have hcas_xor : xor (cascadeBool x₁ a₀ cs' ancs') (cascadeBool x a₀ cs' ancs') =
        ((x c₀ && x c₁) && decide (∀ c ∈ cs'.take ancs'.length, x c = true)) := by
      cases hcr : (x c₀ && x c₁)
      · have hx1_eq : x₁ = x := by ext q; by_cases hqa : q = a₀ <;> simp [x₁, hcr, hqa]
        rw [hx1_eq, Bool.xor_self, Bool.false_and]
      · have hx1_bf : x₁ = bitFlip a₀ x := by
          ext q; by_cases hqa : q = a₀ <;> simp [x₁, hcr, hqa, bitFlip_apply]
        rw [hx1_bf, cascadeBool_bitFlip_xor a₀ cs' ancs' hcs'_len hancs'_nodup ha0_ancs' ha0_cs'
          hdisj' x, Bool.true_and]
    have hall_iff : decide (∀ c ∈ c₀ :: c₁ :: cs', x c = true) =
        (x (cs'.getLast hcs'_ne) &&
          ((x c₀ && x c₁) && decide (∀ c ∈ cs'.take ancs'.length, x c = true))) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.mem_cons, forall_eq_or_imp, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨h0, h1, hcs'⟩ ↦ ⟨hcs' _ (List.getLast_mem hcs'_ne), ⟨h0, h1⟩,
        fun c hc ↦ hcs' c (List.mem_of_mem_take hc)⟩, ?_⟩
      rintro ⟨hlast, ⟨h0, h1⟩, htake⟩
      refine ⟨h0, h1, fun c hc ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hil : i < ancs'.length
      · exact htake _ (List.mem_iff_getElem.mpr ⟨i, by simp [hil, hcs'_len], by simp⟩)
      · have hie : i = cs'.length - 1 := by omega
        simpa [hie, List.getLast_eq_getElem] using hlast
    ext q; by_cases hqt : q = t
    · rw [hqt, Function.update_self, Function.update_self, Function.update_of_ne hlast_ne_t, hcas2]
      dsimp only [y₁]
      rw [Function.update_self, hx1_last]
      have hx1t : x₁ t = x t := Function.update_of_ne ha0t.symm _ _
      rw [hx1t]
      have hxor_rew :
          xor (xor (x t) (x (cs'.getLast hcs'_ne) && cascadeBool x₁ a₀ cs' ancs'))
            (x (cs'.getLast hcs'_ne) && cascadeBool x a₀ cs' ancs') =
          xor (x t) (x (cs'.getLast hcs'_ne) &&
            xor (cascadeBool x₁ a₀ cs' ancs') (cascadeBool x a₀ cs' ancs')) :=
        bool_xor_and_xor _ _ _ _
      rw [hxor_rew, hcas_xor, ← hall_iff]
      by_cases hall : ∀ c ∈ c₀ :: c₁ :: cs', x c = true
      · simp only [eq_true hall, decide_true, ↓reduceIte, Bool.xor_true, bitFlip_same]
      · simp only [eq_false hall, decide_false, ↓reduceIte, Bool.xor_false]
    · simp only [Function.update_of_ne hqt]
      split_ifs <;> simp [bitFlip_ne x hqt]
  | [], _ | [_], _ => simp at hcs_len
  | _ :: _ :: _, [] => simp at hcs_len hancs_len; omega

/-- Every borrowable ancilla in `barencoVChain` is restored to its initial bit value. -/
theorem barencoVChain_ancilla_invariant {n : ℕ} {cs : List (Fin n)} {t : Fin n}
    {ancs : List (Fin n)} (hcs_len : 3 ≤ cs.length) (hancs_len : ancs.length = cs.length - 2)
    (hancs_nodup : ancs.Nodup) (ht_cs : t ∉ cs) (ht_ancs : t ∉ ancs)
    (hdisj : ∀ c ∈ cs, c ∉ ancs) (x : Fin n → Bool) {a : Fin n} (ha : a ∈ ancs) :
    elemCircuitEquiv (barencoVChain cs t ancs) x a = x a := by
  rw [barencoVChain_elemCircuitEquiv hcs_len hancs_len hancs_nodup ht_cs ht_ancs hdisj x]
  split_ifs
  · exact bitFlip_ne x (fun h ↦ ht_ancs (h ▸ ha))
  · rfl

/-- Unitary correctness of Barenco et al. (1995) Lemma 7.2 V-chain on `QubitSpace n`. -/
theorem barencoVChain_elemCircuitUnitary {n : ℕ} {cs : List (Fin n)} {t : Fin n}
    {ancs : List (Fin n)} (hcs_len : 3 ≤ cs.length) (hancs_len : ancs.length = cs.length - 2)
    (hancs_nodup : ancs.Nodup) (ht_cs : t ∉ cs) (ht_ancs : t ∉ ancs)
    (hdisj : ∀ c ∈ cs, c ∉ ancs) :
    elemCircuitUnitary (barencoVChain cs t ancs) =
      multiControlledX (pos := cs.toFinset) (neg := ∅) (by simpa using ht_cs)
        (Finset.notMem_empty t) := by
  refine qubitSpace_linearIsometryEquiv_ext_ket fun x ↦ ?_
  rw [elemCircuitUnitary_ket_of_isClassical (barencoVChain_elemCircuitIsClassical cs t ancs),
    barencoVChain_elemCircuitEquiv hcs_len hancs_len hancs_nodup ht_cs ht_ancs hdisj x,
    multiControlledX_ket, ctrlFlipEquiv_apply]
  have hcond : ctrlCond cs.toFinset ∅ x = decide (∀ c ∈ cs, x c = true) := by
    simp [ctrlCond_def]
  rw [hcond]; by_cases h : ∀ c ∈ cs, x c = true <;> simp [h]

/-- Pure-Toffoli multi-controlled-$X$ on `cs` targeting `t` using a single Toffoli when
`cs.length = 2` and `barencoVChain` when `cs.length ≥ 3`. -/
def barencoTwoOrVChain {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ancs : List (Fin n)) :
    List (ElementaryGate n) :=
  match cs with
  | [c₁, c₂] => if h : c₁ ≠ t ∧ c₂ ≠ t then [.toffoli c₁ c₂ t h.1 h.2] else []
  | _ => barencoVChain cs t ancs

lemma barencoTwoOrVChain_def {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ancs : List (Fin n)) :
    barencoTwoOrVChain cs t ancs = match cs with
      | [c₁, c₂] => if h : c₁ ≠ t ∧ c₂ ≠ t then [.toffoli c₁ c₂ t h.1 h.2] else []
      | _ => barencoVChain cs t ancs := by cases cs <;> rfl

private lemma barencoTwoOrVChain_counts {n : ℕ} (cs : List (Fin n)) (t : Fin n)
    (ancs : List (Fin n)) (hlen : 2 ≤ cs.length) (ha : ancs.length = cs.length - 2) :
    elemCountH (barencoTwoOrVChain cs t ancs) = 0 ∧
      elemCountZ (barencoTwoOrVChain cs t ancs) = 0 ∧
      elemCountX (barencoTwoOrVChain cs t ancs) = 0 ∧
      elemCountCX (barencoTwoOrVChain cs t ancs) = 0 ∧
      elemCountToffoli (barencoTwoOrVChain cs t ancs) ≤ 4 * (cs.length - 1) := by
  match cs with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [c₁, c₂] => rw [barencoTwoOrVChain]; split_ifs <;> simp
  | c₀ :: c₁ :: c₂ :: cs' =>
    dsimp [barencoTwoOrVChain]
    have hc := barencoVChain_counts (c₀ :: c₁ :: c₂ :: cs') t ancs
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.trans (by rw [ha]; simp)⟩

private lemma barencoTwoOrVChain_elemCircuitUnitary {n : ℕ} {cs : List (Fin n)} {t : Fin n}
    {ancs : List (Fin n)} (hcs_len : 2 ≤ cs.length) (hancs_len : ancs.length = cs.length - 2)
    (hancs_nodup : ancs.Nodup) (ht_cs : t ∉ cs) (ht_ancs : t ∉ ancs)
    (hdisj : ∀ c ∈ cs, c ∉ ancs) :
    elemCircuitUnitary (barencoTwoOrVChain cs t ancs) =
      multiControlledX (pos := cs.toFinset) (neg := ∅) (by simpa using ht_cs)
        (Finset.notMem_empty t) := by
  match cs with
  | [] | [_] => simp at hcs_len
  | [c₁, c₂] =>
    have h1 : c₁ ≠ t := fun h ↦ ht_cs (by simp [h])
    have h2 : c₂ ≠ t := fun h ↦ ht_cs (by simp [h])
    rw [barencoTwoOrVChain]; split_ifs with hpair
    swap; · exact absurd ⟨h1, h2⟩ hpair
    simp only [elemCircuitUnitary_cons, elemCircuitUnitary_nil,
      LinearIsometryEquiv.trans_refl, elemGateUnitary_toffoli, toffoliOp_def]
    congr 2; ext z; simp
  | c₀ :: c₁ :: c₂ :: cs' =>
    dsimp [barencoTwoOrVChain]
    exact barencoVChain_elemCircuitUnitary (by simp) hancs_len hancs_nodup ht_cs ht_ancs hdisj

/-- Barenco et al. (1995) Lemma 7.3 decomposition of multi-controlled-$X$ on `C` targeting `t`
using a single borrowable ancilla `b`. -/
noncomputable def barencoSingleAncilla {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    List (ElementaryGate n) :=
  match C.toList with
  | [] => [.x t]
  | [c] => if h : c ≠ t then [.cx c t h] else []
  | [c₁, c₂] => if h : c₁ ≠ t ∧ c₂ ≠ t then [.toffoli c₁ c₂ t h.1 h.2] else []
  | cs =>
    let m₁ := (cs.length + 1) / 2
    let cs₁ := cs.take m₁
    let cs₂ := cs.drop m₁
    let g₁ := barencoTwoOrVChain cs₁ b (cs₂.take (cs₁.length - 2))
    let g₂ := barencoTwoOrVChain (b :: cs₂) t (cs₁.take (cs₂.length - 1))
    g₁ ++ g₂ ++ g₁ ++ g₂

lemma barencoSingleAncilla_def {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    barencoSingleAncilla C t b = match C.toList with
      | [] => [.x t]
      | [c] => if h : c ≠ t then [.cx c t h] else []
      | [c₁, c₂] => if h : c₁ ≠ t ∧ c₂ ≠ t then [.toffoli c₁ c₂ t h.1 h.2] else []
      | cs =>
        let m₁ := (cs.length + 1) / 2
        let cs₁ := cs.take m₁
        let cs₂ := cs.drop m₁
        let g₁ := barencoTwoOrVChain cs₁ b (cs₂.take (cs₁.length - 2))
        let g₂ := barencoTwoOrVChain (b :: cs₂) t (cs₁.take (cs₂.length - 1))
        g₁ ++ g₂ ++ g₁ ++ g₂ := by rfl

lemma barencoSingleAncilla_counts {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountH (barencoSingleAncilla C t b) = 0 ∧
      elemCountZ (barencoSingleAncilla C t b) = 0 ∧
      elemCountX (barencoSingleAncilla C t b) = (if C = ∅ then 1 else 0) ∧
      elemCountCX (barencoSingleAncilla C t b) ≤ (if C.card = 1 then 1 else 0) ∧
      elemCountToffoli (barencoSingleAncilla C t b) ≤ 8 * C.card := by
  have hlen : C.toList.length = C.card := Finset.length_toList C
  have htoF : C.toList.toFinset = C := by ext x; simp
  rw [barencoSingleAncilla_def]
  cases hcs : C.toList with
  | nil =>
    have hC : C = ∅ := by rw [← htoF, hcs]; rfl
    simp [hC]
  | cons a l =>
    have hCne : C ≠ ∅ := by intro h; simp [h] at hcs
    cases l with
    | nil =>
      have hcard : C.card = 1 := by rw [← hlen, hcs]; rfl
      simp only [hCne, hcard, ↓reduceIte]; split_ifs <;> simp
    | cons a₂ l₂ =>
      cases l₂ with
      | nil =>
        have hcard : C.card = 2 := by rw [← hlen, hcs]; rfl
        simp only [hCne, hcard, ↓reduceIte]; split_ifs <;> simp
      | cons a₃ l₃ =>
        have hcard : C.card = l₃.length + 3 := by rw [← hlen, hcs]; simp
        dsimp only
        set cs := a :: a₂ :: a₃ :: l₃
        set m₁ := (cs.length + 1) / 2
        set cs₁ := cs.take m₁
        set cs₂ := cs.drop m₁
        have hcs_len : cs.length = l₃.length + 3 := rfl
        have hm1 : cs₁.length = m₁ := by simp [cs₁, m₁]; omega
        have hm2 : cs₂.length = cs.length - m₁ := List.length_drop
        have hg1 := barencoTwoOrVChain_counts cs₁ b (cs₂.take (cs₁.length - 2))
          (by simp [hm1, m₁, hcs_len]; omega)
          (by simp [List.length_take, hm1, hm2, m₁, hcs_len]; omega)
        have hg2 := barencoTwoOrVChain_counts (b :: cs₂) t (cs₁.take (cs₂.length - 1))
          (by simp [hm2, m₁, hcs_len]; omega)
          (by simp [List.length_take, hm1, hm2, m₁, hcs_len]; omega)
        refine ⟨by simp [hg1.1, hg2.1], by simp [hg1.2.1, hg2.2.1],
          by simp [hg1.2.2.1, hg2.2.2.1, hCne], by simp [hg1.2.2.2.1, hg2.2.2.2.1], ?_⟩
        simp only [elemCountToffoli_append]
        have ht1 := hg1.2.2.2.2
        have ht2 := hg2.2.2.2.2
        have hb2 : (b :: cs₂).length = cs₂.length + 1 := rfl
        omega

/-- Toffoli count bound for `barencoSingleAncilla`: at most $8n + 16$ Toffoli gates. -/
theorem barencoSingleAncilla_countToffoli_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountToffoli (barencoSingleAncilla C t b) ≤ 8 * n + 16 := by
  have h1 := (barencoSingleAncilla_counts C t b).2.2.2.2
  have h2 : C.card ≤ n := by simpa using Finset.card_le_univ C
  omega

/-- $\mathrm{CX}$ count bound for `barencoSingleAncilla`: at most $1$ $\mathrm{CX}$ gate. -/
theorem barencoSingleAncilla_countCX_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountCX (barencoSingleAncilla C t b) ≤ 1 := by
  have h := (barencoSingleAncilla_counts C t b).2.2.2.1; split_ifs at h <;> omega

private lemma four_stage_mcx_eq {n : ℕ} {C₁ C₂ : Finset (Fin n)} {t b : Fin n}
    (ht1 : t ∉ C₁) (hb2 : b ∉ C₂) (hb1 : b ∉ C₁) (ht2 : t ∉ C₂) (hbt : b ≠ t) :
    (multiControlledX (pos := C₁) (neg := ∅) hb1 (Finset.notMem_empty b)).trans
      ((multiControlledX (pos := insert b C₂) (neg := ∅)
        (by simp [Finset.mem_insert, hbt.symm, ht2]) (Finset.notMem_empty t)).trans
        ((multiControlledX (pos := C₁) (neg := ∅) hb1 (Finset.notMem_empty b)).trans
          (multiControlledX (pos := insert b C₂) (neg := ∅)
            (by simp [Finset.mem_insert, hbt.symm, ht2]) (Finset.notMem_empty t)))) =
      multiControlledX (pos := C₁ ∪ C₂) (neg := ∅) (Finset.notMem_union.mpr ⟨ht1, ht2⟩)
        (Finset.notMem_empty t) := by
  refine qubitSpace_linearIsometryEquiv_ext_ket fun x ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply, multiControlledX_ket, ctrlFlipEquiv_apply,
    ctrlCond_def, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
    Finset.mem_insert, Finset.mem_union, or_imp, forall_and, decide_eq_true_eq]
  have hbf_c1 : ∀ z c, c ∈ C₁ → bitFlip b z c = z c :=
    fun z c hc ↦ bitFlip_ne z fun h ↦ hb1 (h ▸ hc)
  have hbf_c2 : ∀ z c, c ∈ C₂ → bitFlip t z c = z c :=
    fun z c hc ↦ bitFlip_ne z fun h ↦ ht2 (h ▸ hc)
  have hbf_b : ∀ z, bitFlip t z b = z b := fun z ↦ bitFlip_ne z hbt
  have hbf_c2b : ∀ z c, c ∈ C₂ → bitFlip b z c = z c :=
    fun z c hc ↦ bitFlip_ne z fun h ↦ hb2 (h ▸ hc)
  have hbf_c1t : ∀ z c, c ∈ C₁ → bitFlip t z c = z c :=
    fun z c hc ↦ bitFlip_ne z fun h ↦ ht1 (h ▸ hc)
  have hc1_bf_b : ∀ z, (∀ c ∈ C₁, bitFlip b z c = true) ↔ (∀ c ∈ C₁, z c = true) :=
    fun z ↦ forall₂_congr fun c hc ↦ by rw [hbf_c1 z c hc]
  have hc1_bf_t : ∀ z, (∀ c ∈ C₁, bitFlip t z c = true) ↔ (∀ c ∈ C₁, z c = true) :=
    fun z ↦ forall₂_congr fun c hc ↦ by rw [hbf_c1t z c hc]
  have hc2_bf_b : ∀ z, (∀ c ∈ C₂, bitFlip b z c = true) ↔ (∀ c ∈ C₂, z c = true) :=
    fun z ↦ forall₂_congr fun c hc ↦ by rw [hbf_c2b z c hc]
  have hc2_bf_t : ∀ z, (∀ c ∈ C₂, bitFlip t z c = true) ↔ (∀ c ∈ C₂, z c = true) :=
    fun z ↦ forall₂_congr fun c hc ↦ by rw [hbf_c2 z c hc]
  by_cases h1 : ∀ c ∈ C₁, x c = true <;> by_cases h2 : ∀ c ∈ C₂, x c = true
  · cases hxb : x b
    · simp only [eq_true h1, ↓reduceIte, forall_eq, bitFlip_same, hxb, Bool.not_false, hc2_bf_b,
        eq_true h2, and_self, hc1_bf_t, hc1_bf_b, hbf_b, Bool.not_true, Bool.false_eq_true,
        hc2_bf_t, and_true, ket_inj]
      rw [bitFlip_comm b t, bitFlip_bitFlip]
    · simp [eq_true h1, eq_true h2, hxb, hc1_bf_b, hc2_bf_b, bitFlip_same, bitFlip_bitFlip]
  · simp [eq_true h1, eq_false h2, hc1_bf_b, hc2_bf_b, bitFlip_bitFlip]
  · cases hxb : x b
    · simp [eq_false h1, eq_true h2, hxb]
    · simp [eq_false h1, eq_true h2, hxb, hc1_bf_t, hc2_bf_t, hbf_b, bitFlip_bitFlip]
  · simp [eq_false h1, eq_false h2]

/-- Unitary correctness of Barenco et al. (1995) Lemma 7.3 on `QubitSpace n` using a single
borrowable ancilla `b` (no ancilla needed when $|C| \le 2$). -/
theorem barencoSingleAncilla_elemCircuitUnitary {n : ℕ} {C : Finset (Fin n)} {t b : Fin n}
    (ht : t ∉ C) (hb : 3 ≤ C.card → b ∉ insert t C) :
    elemCircuitUnitary (barencoSingleAncilla C t b) =
      multiControlledX (pos := C) (neg := ∅) ht (Finset.notMem_empty t) := by
  have htoF : C.toList.toFinset = C := by ext x; simp
  have hnodup : C.toList.Nodup := Finset.nodup_toList C
  have hlen : C.toList.length = C.card := Finset.length_toList C
  rw [barencoSingleAncilla_def]
  cases hcs : C.toList with
  | nil =>
    have hC : C = ∅ := by rw [← htoF, hcs]; rfl
    subst hC; refine qubitSpace_linearIsometryEquiv_ext_ket fun x ↦ ?_
    simp [pauliXOp_ket, ctrlCond_def]
  | cons a l =>
    cases l with
    | nil =>
      have hC : C = {a} := by rw [← htoF, hcs]; simp
      have hat : a ≠ t := fun h ↦ ht (by rw [hC, h]; simp)
      subst hC; simp [hat, cnotOp_def]
    | cons a₂ l₂ =>
      cases l₂ with
      | nil =>
        have hC : C = {a, a₂} := by rw [← htoF, hcs]; simp
        have h1 : a ≠ t := fun h ↦ ht (by rw [hC, h]; simp)
        have h2 : a₂ ≠ t := fun h ↦ ht (by rw [hC, h]; simp)
        subst hC; dsimp only; split_ifs with hpair
        swap; · exact absurd ⟨h1, h2⟩ hpair
        simp only [elemCircuitUnitary_cons, elemCircuitUnitary_nil,
          LinearIsometryEquiv.trans_refl, elemGateUnitary_toffoli, toffoliOp_def]
      | cons a₃ l₃ =>
        have h3 : 3 ≤ C.card := by rw [← hlen, hcs]; simp
        have hb' := hb h3
        have hbt : b ≠ t := fun h ↦ hb' (by simp [h])
        have hbC : b ∉ C := fun h ↦ hb' (Finset.mem_insert_of_mem h)
        dsimp only
        set cs := a :: a₂ :: a₃ :: l₃
        have hcs_nodup : cs.Nodup := hcs ▸ hnodup
        have hcs_toF : cs.toFinset = C := hcs ▸ htoF
        set m₁ := (cs.length + 1) / 2
        set cs₁ := cs.take m₁
        set cs₂ := cs.drop m₁
        have hsplit : cs₁ ++ cs₂ = cs := List.take_append_drop m₁ cs
        have hnd := List.nodup_append.mp (hsplit.symm ▸ hcs_nodup)
        have hcs1_nd : cs₁.Nodup := hnd.1
        have hcs2_nd : cs₂.Nodup := hnd.2.1
        have hdisj12 : List.Disjoint cs₁ cs₂ := fun _ hx hy ↦ hnd.2.2 _ hx _ hy rfl
        have hcs1_len : cs₁.length = m₁ := by simp [cs₁, m₁]; omega
        have hcs2_len : cs₂.length = cs.length - m₁ := List.length_drop
        have ht_cs1 : t ∉ cs₁ := fun h ↦ ht (hcs_toF ▸ List.mem_toFinset.mpr
          (hsplit ▸ List.mem_append_left cs₂ h))
        have ht_cs2 : t ∉ cs₂ := fun h ↦ ht (hcs_toF ▸ List.mem_toFinset.mpr
          (hsplit ▸ List.mem_append_right cs₁ h))
        have hb_cs1 : b ∉ cs₁ := fun h ↦ hbC (hcs_toF ▸ List.mem_toFinset.mpr
          (hsplit ▸ List.mem_append_left cs₂ h))
        have hb_cs2 : b ∉ cs₂ := fun h ↦ hbC (hcs_toF ▸ List.mem_toFinset.mpr
          (hsplit ▸ List.mem_append_right cs₁ h))
        have hg1_u : elemCircuitUnitary (barencoTwoOrVChain cs₁ b (cs₂.take (cs₁.length - 2))) =
            multiControlledX (pos := cs₁.toFinset) (neg := ∅)
              (by simpa using hb_cs1) (Finset.notMem_empty b) :=
          barencoTwoOrVChain_elemCircuitUnitary (by simp [hcs1_len, m₁, cs]; omega)
            (by simp [List.length_take, hcs1_len, hcs2_len, m₁, cs]; omega) hcs2_nd.take hb_cs1
            (fun h ↦ hb_cs2 (List.mem_of_mem_take h))
            (fun c hc h ↦ hdisj12 hc (List.mem_of_mem_take h))
        have hg2_u : elemCircuitUnitary
              (barencoTwoOrVChain (b :: cs₂) t (cs₁.take (cs₂.length - 1))) =
            multiControlledX (pos := insert b cs₂.toFinset) (neg := ∅)
              (by simp only [Finset.mem_insert, List.mem_toFinset, not_or]; exact ⟨hbt.symm,
                ht_cs2⟩)
              (Finset.notMem_empty t) := by
          have hres := barencoTwoOrVChain_elemCircuitUnitary (cs := b :: cs₂) (t := t)
            (ancs := cs₁.take (cs₂.length - 1)) (by simp [hcs2_len, m₁, cs]; omega)
            (by simp [List.length_take, hcs1_len, hcs2_len, m₁, cs]; omega) hcs1_nd.take
            (by simp [hbt.symm, ht_cs2]) (fun h ↦ ht_cs1 (List.mem_of_mem_take h))
            (fun c hc h ↦ by
              have hm := List.mem_of_mem_take h
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hb_cs1 hm
              · exact hdisj12 hm hc')
          simpa only [List.toFinset_cons] using hres
        simp only [elemCircuitUnitary_append, hg1_u, hg2_u]
        have h4 := four_stage_mcx_eq (C₁ := cs₁.toFinset) (C₂ := cs₂.toFinset)
          (by simpa using ht_cs1) (by simpa using hb_cs2) (by simpa using hb_cs1)
          (by simpa using ht_cs2) hbt
        rw [LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.trans_assoc] at h4
        rw [h4]; congr 2; rw [← List.toFinset_append, hsplit, hcs_toF]

/-- Multi-controlled-$Z$ gate circuit on `C` using target `t ∈ C` and borrowable qubit `b ∉ C`. -/
noncomputable def mczCircuit {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    List (ElementaryGate n) :=
  if C.card ≤ 1 then [.z t]
  else [.h t] ++ barencoSingleAncilla (C.erase t) t b ++ [.h t]

lemma mczCircuit_def {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    mczCircuit C t b = if C.card ≤ 1 then [.z t]
      else [.h t] ++ barencoSingleAncilla (C.erase t) t b ++ [.h t] := by rfl

lemma mczCircuit_countH_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountH (mczCircuit C t b) ≤ 2 := by
  dsimp [mczCircuit]; split_ifs <;> simp [(barencoSingleAncilla_counts (C.erase t) t b).1]

lemma mczCircuit_countZ_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountZ (mczCircuit C t b) ≤ 1 := by
  dsimp [mczCircuit]; split_ifs <;> simp [(barencoSingleAncilla_counts (C.erase t) t b).2.1]

lemma mczCircuit_countX {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountX (mczCircuit C t b) = 0 := by
  dsimp [mczCircuit]; split_ifs with h
  · simp
  · have hne : C.erase t ≠ ∅ := by
      intro he
      have hc := congrArg Finset.card he
      rw [Finset.card_empty] at hc
      have := Finset.pred_card_le_card_erase (s := C) (a := t); omega
    simp [(barencoSingleAncilla_counts (C.erase t) t b).2.2.1, hne]

lemma mczCircuit_countCX_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountCX (mczCircuit C t b) ≤ 1 := by
  dsimp [mczCircuit]; split_ifs
  · simp
  · simpa using barencoSingleAncilla_countCX_le (C.erase t) t b

lemma mczCircuit_countToffoli_le {n : ℕ} (C : Finset (Fin n)) (t b : Fin n) :
    elemCountToffoli (mczCircuit C t b) ≤ 8 * n + 16 := by
  dsimp [mczCircuit]; split_ifs
  · simp
  · simpa using barencoSingleAncilla_countToffoli_le (C.erase t) t b

/-- Unitary correctness of `mczCircuit C t b` realizing `multiControlledZ C` on `QubitSpace n`. -/
theorem mczCircuit_elemCircuitUnitary {n : ℕ} {C : Finset (Fin n)} {t b : Fin n}
    (ht : t ∈ C) (hb : 4 ≤ C.card → b ∉ C) :
    elemCircuitUnitary (mczCircuit C t b) = multiControlledZ C := by
  dsimp [mczCircuit]; split_ifs with h
  · have hC : C = {t} := (Finset.card_le_one.mp h |> fun hu ↦
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, fun y hy ↦ hu y hy t ht⟩)
    subst hC; simp
  · have herase_card : (C.erase t).card = C.card - 1 := Finset.card_erase_of_mem ht
    have hb' : 3 ≤ (C.erase t).card → b ∉ insert t (C.erase t) := fun h3 ↦ by
      rw [Finset.insert_erase ht]; exact hb (by omega)
    have hmcx := barencoSingleAncilla_elemCircuitUnitary (Finset.notMem_erase t C) hb'
    simp only [elemCircuitUnitary_append, elemCircuitUnitary_cons, elemCircuitUnitary_nil,
      LinearIsometryEquiv.trans_refl, elemGateUnitary_h, hmcx]
    have hhad := hadamardOp_trans_multiControlledX_trans_hadamardOp (Finset.notMem_erase t C)
    rw [Finset.insert_erase ht] at hhad
    exact hhad

/-- Controlled lift of a single classical gate with control `ctrl` and borrowable qubit `b`. -/
def ctrlLiftGate {n : ℕ} (ctrl b : Fin n) : ElementaryGate n → List (ElementaryGate n)
  | .h _ | .z _ => []
  | .x t => if h : ctrl ≠ t then [.cx ctrl t h] else []
  | .cx c t hc => if h : ctrl ≠ t then [.toffoli ctrl c t h hc] else []
  | .toffoli c₁ c₂ t _ _ => barencoVChain [ctrl, c₁, c₂] t [b]

lemma ctrlLiftGate_def {n : ℕ} (ctrl b : Fin n) (g : ElementaryGate n) :
    ctrlLiftGate ctrl b g = match g with
      | .h _ | .z _ => []
      | .x t => if h : ctrl ≠ t then [.cx ctrl t h] else []
      | .cx c t hc => if h : ctrl ≠ t then [.toffoli ctrl c t h hc] else []
      | .toffoli c₁ c₂ t _ _ => barencoVChain [ctrl, c₁, c₂] t [b] := by cases g <;> rfl

/-- Controlled lift of a circuit using per-gate borrowable qubit map `bOf`. -/
def ctrlLiftCircuitWith {n : ℕ} (ctrl : Fin n) (bOf : ElementaryGate n → Fin n)
    (gs : List (ElementaryGate n)) : List (ElementaryGate n) :=
  gs.flatMap fun g ↦ ctrlLiftGate ctrl (bOf g) g

lemma ctrlLiftCircuitWith_def {n : ℕ} (ctrl : Fin n) (bOf : ElementaryGate n → Fin n)
    (gs : List (ElementaryGate n)) :
    ctrlLiftCircuitWith ctrl bOf gs = gs.flatMap fun g ↦ ctrlLiftGate ctrl (bOf g) g := by rfl

/-- Controlled lift of a circuit using a fixed borrowable ancilla `b`. -/
def ctrlLiftCircuit {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    List (ElementaryGate n) :=
  ctrlLiftCircuitWith ctrl (fun _ ↦ b) gs

lemma ctrlLiftCircuit_def {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    ctrlLiftCircuit ctrl b gs = ctrlLiftCircuitWith ctrl (fun _ ↦ b) gs := by rfl

@[simp] lemma ctrlLiftCircuit_nil {n : ℕ} (ctrl b : Fin n) :
    ctrlLiftCircuit ctrl b [] = [] := by rfl

@[simp] lemma ctrlLiftCircuit_cons {n : ℕ} (ctrl b : Fin n) (g : ElementaryGate n)
    (gs : List (ElementaryGate n)) :
    ctrlLiftCircuit ctrl b (g :: gs) =
      ctrlLiftGate ctrl b g ++ ctrlLiftCircuit ctrl b gs := by rfl

@[simp] lemma ctrlLiftCircuit_append {n : ℕ} (ctrl b : Fin n)
    (gs₁ gs₂ : List (ElementaryGate n)) :
    ctrlLiftCircuit ctrl b (gs₁ ++ gs₂) =
      ctrlLiftCircuit ctrl b gs₁ ++ ctrlLiftCircuit ctrl b gs₂ := by
  simp [ctrlLiftCircuit, ctrlLiftCircuitWith, List.flatMap_append]

private lemma ctrlLiftGate_counts (n : ℕ) (ctrl b : Fin n) (g : ElementaryGate n) :
    elemCountH (ctrlLiftGate ctrl b g) = 0 ∧ elemCountZ (ctrlLiftGate ctrl b g) = 0 ∧
      elemCountX (ctrlLiftGate ctrl b g) = 0 ∧ (ctrlLiftGate ctrl b g).length ≤ 4 := by
  cases g with
  | h _ | z _ => simp [ctrlLiftGate]
  | x t => dsimp [ctrlLiftGate]; split_ifs <;> simp
  | cx c t hc => dsimp [ctrlLiftGate]; split_ifs <;> simp
  | toffoli c₁ c₂ t _ _ =>
    have hc := barencoVChain_counts [ctrl, c₁, c₂] t [b]
    have hlen := elemCount_sum_eq_length (barencoVChain [ctrl, c₁, c₂] t [b])
    simp only [ctrlLiftGate]; refine ⟨hc.1, hc.2.1, hc.2.2.1, by simp at hc; omega⟩

lemma ctrlLiftCircuitWith_counts {n : ℕ} (ctrl : Fin n) (bOf : ElementaryGate n → Fin n)
    (gs : List (ElementaryGate n)) :
    elemCountH (ctrlLiftCircuitWith ctrl bOf gs) = 0 ∧
      elemCountZ (ctrlLiftCircuitWith ctrl bOf gs) = 0 ∧
      elemCountX (ctrlLiftCircuitWith ctrl bOf gs) = 0 := by
  induction gs with
  | nil => simp [ctrlLiftCircuitWith]
  | cons g gs ih =>
    have hg := ctrlLiftGate_counts n ctrl (bOf g) g
    have hcons : ctrlLiftCircuitWith ctrl bOf (g :: gs) =
        ctrlLiftGate ctrl (bOf g) g ++ ctrlLiftCircuitWith ctrl bOf gs := List.flatMap_cons
    rw [hcons, elemCountH_append, elemCountZ_append, elemCountX_append]
    simp only [hg.1, hg.2.1, hg.2.2.1, ih.1, ih.2.1, ih.2.2, add_zero, and_self]

lemma ctrlLiftCircuit_countH {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    elemCountH (ctrlLiftCircuit ctrl b gs) = 0 := (ctrlLiftCircuitWith_counts ctrl _ gs).1

lemma ctrlLiftCircuit_countZ {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    elemCountZ (ctrlLiftCircuit ctrl b gs) = 0 := (ctrlLiftCircuitWith_counts ctrl _ gs).2.1

lemma ctrlLiftCircuit_countX {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    elemCountX (ctrlLiftCircuit ctrl b gs) = 0 := (ctrlLiftCircuitWith_counts ctrl _ gs).2.2

theorem ctrlLiftCircuit_length_le {n : ℕ} (ctrl b : Fin n) (gs : List (ElementaryGate n)) :
    (ctrlLiftCircuit ctrl b gs).length ≤ 4 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := (ctrlLiftGate_counts n ctrl b g).2.2.2
    simp only [ctrlLiftCircuit_cons, List.length_append, List.length_cons]; omega

theorem ctrlLiftGate_elemCircuitDepth_le {n : ℕ} (ctrl b : Fin n) (g : ElementaryGate n) :
    elemCircuitDepth (ctrlLiftGate ctrl b g) ≤ 4 :=
  (elemCircuitDepth_le_length _).trans (ctrlLiftGate_counts n ctrl b g).2.2.2

theorem ctrlLiftCircuit_elemCircuitDepth_le {n : ℕ} (ctrl b : Fin n)
    (gs : List (ElementaryGate n)) :
    elemCircuitDepth (ctrlLiftCircuit ctrl b gs) ≤ 4 * gs.length :=
  (elemCircuitDepth_le_length _).trans (ctrlLiftCircuit_length_le ctrl b gs)

private lemma ctrlLiftGate_elemCircuitEquiv {n : ℕ} {ctrl b : Fin n} {g : ElementaryGate n}
    (hg : elemGateIsClassical g) (hctrl : ctrl ∉ elemGateSupport g) (hb : b ∉ elemGateSupport g)
    (hbc : b ≠ ctrl) (x : Fin n → Bool) :
    elemCircuitEquiv (ctrlLiftGate ctrl b g) x = if x ctrl then elemGateEquiv g x else x := by
  cases g with
  | h _ | z _ => simp at hg
  | x t =>
    have hct : ctrl ≠ t := fun h ↦ hctrl (by simp [h])
    rw [ctrlLiftGate, dite_eq_left hct]
    simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl, elemGateEquiv_cx,
      elemGateEquiv_x]
  | cx c t hc =>
    have hct : ctrl ≠ t := fun h ↦ hctrl (by simp [h])
    rw [ctrlLiftGate, dite_eq_left hct]
    simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_refl,
      elemGateEquiv_toffoli, elemGateEquiv_cx]
    cases x ctrl <;> simp
  | toffoli c₁ c₂ t h₁ h₂ =>
    have ht_cs : t ∉ [ctrl, c₁, c₂] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ hctrl (by simp [h]), h₁.symm, h₂.symm⟩
    have ht_b : t ∉ [b] := fun h ↦ hb (by simp at h; simp [h])
    have hdisj : ∀ c ∈ [ctrl, c₁, c₂], c ∉ [b] := by
      intro c hc hb'; simp only [List.mem_singleton] at hb'; subst hb'
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hbc rfl
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · exact hb (by simp)
        · simp only [List.mem_singleton] at hc''; subst hc''; exact hb (by simp)
    have hbv := barencoVChain_elemCircuitEquiv (cs := [ctrl, c₁, c₂]) (t := t) (ancs := [b])
      (by simp) rfl (List.nodup_singleton b) ht_cs ht_b hdisj x
    simp only [ctrlLiftGate, hbv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, elemGateEquiv_toffoli]
    cases x ctrl <;> simp

/-- Classical bitstring permutation realized by `ctrlLiftCircuitWith`. -/
theorem ctrlLiftCircuitWith_elemCircuitEquiv {n : ℕ} {ctrl : Fin n}
    {bOf : ElementaryGate n → Fin n} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs)
    (hsupp : ∀ g ∈ gs, ctrl ∉ elemGateSupport g ∧ bOf g ∉ elemGateSupport g ∧ bOf g ≠ ctrl)
    (x : Fin n → Bool) :
    elemCircuitEquiv (ctrlLiftCircuitWith ctrl bOf gs) x =
      if x ctrl then elemCircuitEquiv gs x else x := by
  induction gs generalizing x with
  | nil => simp [ctrlLiftCircuitWith]
  | cons g gs ih =>
    rw [elemCircuitIsClassical_cons] at hgs
    have hg := hsupp g List.mem_cons_self
    have hgs' : ∀ g' ∈ gs,
        ctrl ∉ elemGateSupport g' ∧ bOf g' ∉ elemGateSupport g' ∧ bOf g' ≠ ctrl :=
      fun g' hg' ↦ hsupp g' (List.mem_cons_of_mem g hg')
    simp only [ctrlLiftCircuitWith, List.flatMap_cons] at ih ⊢
    rw [elemCircuitEquiv_append, Equiv.trans_apply,
      ctrlLiftGate_elemCircuitEquiv hgs.1 hg.1 hg.2.1 hg.2.2 x]
    by_cases hc : x ctrl = true
    · have hctrl_eq : elemGateEquiv g x ctrl = true := by
        rwa [elemGateEquiv_apply_of_notMem hg.1 x]
      simp [hc, hctrl_eq, ih hgs.2 hgs' (elemGateEquiv g x)]
    · simp [hc, ih hgs.2 hgs' x]

/-- Classical bitstring permutation realized by `ctrlLiftCircuit`. -/
theorem ctrlLiftCircuit_elemCircuitEquiv {n : ℕ} {ctrl b : Fin n} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs) (hbc : b ≠ ctrl)
    (hsupp : ∀ g ∈ gs, ctrl ∉ elemGateSupport g ∧ b ∉ elemGateSupport g) (x : Fin n → Bool) :
    elemCircuitEquiv (ctrlLiftCircuit ctrl b gs) x =
      if x ctrl then elemCircuitEquiv gs x else x :=
  ctrlLiftCircuitWith_elemCircuitEquiv hgs (fun g hg ↦ ⟨(hsupp g hg).1, (hsupp g hg).2, hbc⟩) x

/-- Action of `ctrlLiftCircuit` on computational basis kets. -/
theorem ctrlLiftCircuit_ket {n : ℕ} {ctrl b : Fin n} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs) (hbc : b ≠ ctrl)
    (hsupp : ∀ g ∈ gs, ctrl ∉ elemGateSupport g ∧ b ∉ elemGateSupport g) (x : Fin n → Bool) :
    elemCircuitUnitary (ctrlLiftCircuit ctrl b gs) (ket x) =
      if x ctrl then elemCircuitUnitary gs (ket x) else ket x := by
  have hc : elemCircuitIsClassical (ctrlLiftCircuit ctrl b gs) :=
    (elemCircuitIsClassical_iff_countH_countZ _).mpr
      ⟨ctrlLiftCircuit_countH ctrl b gs, ctrlLiftCircuit_countZ ctrl b gs⟩
  rw [elemCircuitUnitary_ket_of_isClassical hc,
    ctrlLiftCircuit_elemCircuitEquiv hgs hbc hsupp x, elemCircuitUnitary_ket_of_isClassical hgs]
  split_ifs <;> rfl

/-- Coordinate action of `ctrlLiftCircuit` on arbitrary states in `QubitSpace n`. -/
theorem ctrlLiftCircuit_apply {n : ℕ} {ctrl b : Fin n} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs) (hbc : b ≠ ctrl)
    (hsupp : ∀ g ∈ gs, ctrl ∉ elemGateSupport g ∧ b ∉ elemGateSupport g)
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    (elemCircuitUnitary (ctrlLiftCircuit ctrl b gs) ψ).ofLp x =
      if x ctrl then (elemCircuitUnitary gs ψ).ofLp x else ψ.ofLp x := by
  have hc : elemCircuitIsClassical (ctrlLiftCircuit ctrl b gs) :=
    (elemCircuitIsClassical_iff_countH_countZ _).mpr
      ⟨ctrlLiftCircuit_countH ctrl b gs, ctrlLiftCircuit_countZ ctrl b gs⟩
  rw [elemCircuitUnitary_apply_of_isClassical hc, elemCircuitUnitary_apply_of_isClassical hgs]
  have hinv_c : (elemCircuitEquiv gs).symm x ctrl = x ctrl := by
    have h := elemCircuitEquiv_apply_of_notMem (fun g hg ↦ (hsupp g hg).1)
      ((elemCircuitEquiv gs).symm x)
    simpa using h.symm
  by_cases hxc : x ctrl = true
  · have heq : (elemCircuitEquiv (ctrlLiftCircuit ctrl b gs)).symm x =
        (elemCircuitEquiv gs).symm x := by
      rw [Equiv.symm_apply_eq, ctrlLiftCircuit_elemCircuitEquiv hgs hbc hsupp]
      simp [hinv_c, hxc]
    simp [hxc, heq]
  · have heq : (elemCircuitEquiv (ctrlLiftCircuit ctrl b gs)).symm x = x := by
      rw [Equiv.symm_apply_eq, ctrlLiftCircuit_elemCircuitEquiv hgs hbc hsupp]
      simp [hxc]
    simp [hxc, heq]

end BarencoAndControlledLift

section Witnesses

/-- Concrete 3-qubit witness for `mczCircuit` with 2 Hadamards, 1 Toffoli, and 0 $X$ gates. -/
theorem mczCircuit_fin_three_witness :
    let C : Finset (Fin 3) := Finset.univ
    elemCircuitUnitary (mczCircuit C 2 2) = multiControlledZ C ∧
      elemCountH (mczCircuit C 2 2) ≤ 2 ∧ elemCountX (mczCircuit C 2 2) = 0 ∧
      elemCountToffoli (mczCircuit C 2 2) ≤ 8 * 3 + 16 := by
  intro C
  refine ⟨mczCircuit_elemCircuitUnitary (Finset.mem_univ 2) (fun h ↦ by simp [C] at h),
    mczCircuit_countH_le C 2 2, mczCircuit_countX C 2 2, mczCircuit_countToffoli_le C 2 2⟩

/-- Concrete 5-qubit witness for Barenco Lemma 7.2 `barencoVChain` on 3 controls and 1 ancilla. -/
theorem barencoVChain_fin_five_witness :
    let cs : List (Fin 5) := [0, 1, 2]
    let ancs : List (Fin 5) := [4]
    elemCircuitUnitary (barencoVChain cs 3 ancs) =
        multiControlledX (pos := cs.toFinset) (neg := ∅) (by decide)
          (Finset.notMem_empty 3) ∧
      elemCountToffoli (barencoVChain cs 3 ancs) ≤ 4 ∧
      (∀ x : Fin 5 → Bool, elemCircuitEquiv (barencoVChain cs 3 ancs) x 4 = x 4) := by
  intro cs ancs
  have hdisj : ∀ c ∈ cs, c ∉ ancs := by
    intro c hc; simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  refine ⟨barencoVChain_elemCircuitUnitary (by decide) rfl (by decide) (by decide)
      (by decide) hdisj,
    by simpa [cs] using barencoVChain_countToffoli_le (cs := cs) (t := 3) (ancs := ancs) rfl,
    fun x ↦ barencoVChain_ancilla_invariant (by decide) rfl (by decide) (by decide)
      (by decide) hdisj x (by decide)⟩

/-- Concrete 5-qubit witness for Barenco Lemma 7.3 `barencoSingleAncilla` on 3 controls. -/
theorem barencoSingleAncilla_fin_five_witness :
    let C : Finset (Fin 5) := {0, 1, 2}
    elemCircuitUnitary (barencoSingleAncilla C 3 4) =
        multiControlledX (pos := C) (neg := ∅) (by decide) (Finset.notMem_empty 3) ∧
      elemCountToffoli (barencoSingleAncilla C 3 4) ≤ 8 * 5 + 16 := by
  intro C
  exact ⟨barencoSingleAncilla_elemCircuitUnitary (by decide) (fun _ ↦ by decide),
    barencoSingleAncilla_countToffoli_le C 3 4⟩

/-- Concrete 4-qubit witness for `ctrlLiftCircuit` on `[.x 1, .cx 1 2 _]`. -/
theorem ctrlLiftCircuit_fin_four_witness (x : Fin 4 → Bool) :
    let gs : List (ElementaryGate 4) := [.x 1, .cx 1 2 (by decide)]
    elemCircuitUnitary (ctrlLiftCircuit 0 3 gs) (ket x) =
        (if x 0 then elemCircuitUnitary gs (ket x) else ket x) ∧
      elemCircuitDepth (ctrlLiftCircuit 0 3 gs) ≤ 4 * gs.length := by
  intro gs
  refine ⟨ctrlLiftCircuit_ket (by simp [gs]) (by decide) (fun g hg ↦ by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp) x,
    ctrlLiftCircuit_elemCircuitDepth_le 0 3 gs⟩

end Witnesses

end QuantumInformation
