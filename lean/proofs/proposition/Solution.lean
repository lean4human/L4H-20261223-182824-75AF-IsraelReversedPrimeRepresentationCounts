import Target
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

private theorem reverse_not_ending_zero {n : ℕ} (hn : n ≠ 0) :
    israelReverse n % 10 ≠ 0 := by
  unfold israelReverse
  rw [Nat.ofDigits_mod_eq_head!, List.head!_eq_head?_getD, List.head?_reverse]
  have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn
  rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
  rw [Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide : 1 < (10:ℕ)) (List.getLast_mem hne))]
  exact Nat.getLast_digit_ne_zero 10 hn

private theorem reverse_involution {n : ℕ} (hn : n%10 ≠ 0) :
    israelReverse (israelReverse n) = n := by
  unfold israelReverse
  rw [Nat.digits_ofDigits 10 (by decide)]
  · rw [List.reverse_reverse, Nat.ofDigits_digits]
  · intro a ha
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
  · intro h
    have hne : Nat.digits 10 n ≠ [] := by simpa using h
    rw [List.getLast_reverse]
    have headEq : (Nat.digits 10 n).head hne = n%10 := by
      rw [← Nat.head!_digits (by decide : (10 : ℕ) ≠ 1)]
      rw [List.head!_eq_head?_getD, List.head?_eq_some_head hne, Option.getD_some]
    rwa [headEq]

private theorem prime_not_ending_zero {p : ℕ} (hp : p.Prime) : p % 10 ≠ 0 := by
  intro zero
  have hd : 2 ∣ p := (by decide : 2 ∣ 10).trans (Nat.dvd_of_mod_eq_zero zero)
  have eq := (hp.dvd_iff_eq (by decide : (2:ℕ) ≠ 1)).mp hd
  norm_num [eq] at zero

private theorem reversed_prime_test (m : ℕ) :
    (∃ r : ℕ, r.Prime ∧ israelReverse r = m) ↔
      m % 10 ≠ 0 ∧ (israelReverse m).Prime := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨reverse_not_ending_zero hr.ne_zero, by rwa [reverse_involution (prime_not_ending_zero hr)]⟩
  · rintro ⟨hm, hr⟩
    exact ⟨israelReverse m, hr, reverse_involution hm⟩

private theorem addends_eq (n : ℕ) : israelAddends n = israelTest n := by
  classical
  unfold israelAddends israelTest
  apply List.filter_congr
  intro p hp
  have hpn := List.mem_range.1 hp
  congr 1
  apply propext
  constructor
  · rintro ⟨prime, r, hr, eq⟩
    have eq' : israelReverse r = n-p := by omega
    exact ⟨prime, (reversed_prime_test (n-p)).1 ⟨r,hr,eq'⟩⟩
  · rintro ⟨prime, test⟩
    obtain ⟨r, hr, eq⟩ := (reversed_prime_test (n-p)).2 test
    exact ⟨prime,r,hr,by omega⟩

private def fastTest (n : ℕ) : List ℕ :=
  (List.range n).filter (fun p => decide p.Prime &&
    ((n-p)%10 != 0) && decide (israelReverse (n-p)).Prime)

private theorem fastTest_eq (n : ℕ) : israelTest n = fastTest n := by
  classical
  unfold israelTest fastTest
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
  tauto

private theorem counts : (List.range 99).map (fun n => (fastTest (n+1)).length) = israelPrinted := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n _ => addends_eq n, by decide, ?_, ?_⟩
  · intro i
    rw [addends_eq, fastTest_eq]
    apply Option.some.inj
    have idx : i.val < 99 := i.isLt
    have atIndex := congrArg (fun l : List ℕ => l[i.val]?) counts
    rw [List.getElem?_map, List.getElem?_range idx, Option.map_some,
      List.getElem?_eq_getElem i.isLt] at atIndex
    exact atIndex.symm
  · rw [addends_eq, fastTest_eq]
    decide +kernel
