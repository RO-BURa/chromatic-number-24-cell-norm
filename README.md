# 24-cell 노름을 준 ℝ⁴의 채색수는 16

작성일 2026-12-15 (KST). 상태: **계산 보조 증명. Lean 4로 형식화함(`lean/`, `native_decide` 한 곳 사용). 수학자 검토는 받지 않음.**
계산과 문서 작성에 AI Assistant를 사용함.

English: the chromatic number of ℝ⁴ with the 24-cell norm (unit ball = Voronoi cell of D₄) is exactly 16.
Computer-assisted, not peer reviewed. The full proof is in `note-en.md`; a Lean 4 formalization is in `lean/`
(`theorem R4_chromaticNumber : R4.chromaticNumber = 16`).

## 주장

B를 정 24포체(격자 D₄의 Voronoi 다면체)라 하고, B가 단위공인 노름을 ‖·‖라 하자. 좌표로는

    ‖x‖ = (|x_i| 가운데 큰 것 두 개의 합) / 4

거리가 정확히 1인 두 점을 같은 색으로 칠하지 않으면서 ℝ⁴를 칠하는 데 필요한 색의 최소 개수를 χ(ℝ⁴, ‖·‖)라 한다.

> **정리.** χ(ℝ⁴, ‖·‖) = 16. 가측 채색수도 16.
>
> **따름(밀도).** 거리 1을 피하는 가측집합의 상밀도는 848/12721 = 1/(15 + 1/848) 이하. 특히 1/15보다 진짜로 작다.

## 무엇이 새롭고 무엇이 아닌가

| | 내용 | 출처 |
|---|---|---|
| 알려진 것 | 16색이면 충분 (평행다면체 노름이면 항상 2ⁿ색) | Bachoc–Bellitto–Moustrou–Pêcher 2019, 명제 3 |
| 알려진 것 | 밀도 ≤ 1/15, 따라서 색은 15개 이상 | 같은 논문, 정리 5 |
| 추측 | 최대 밀도 = 1/16 | Bachoc–Robins |
| **여기서 한 것** | 밀도 < 1/15 (엄밀한 부등호) → 색은 16개 이상 → 정확히 16 | 이 저장소 |

밀도 추측(1/16) 자체는 **증명하지 못했다.** 밀도 개선 폭은 1.00008배뿐이다. 다만 채색수에는 "1/15보다 진짜로 작다"는 사실만 있으면 된다.

내가 찾은 범위에서 이 노름의 채색수에 대한 가장 최근 서술은 2023년 논문(Hubert–Metzlaff–Moustrou–Riener)의 "15 이상"이다.
더 새로운 결과를 놓쳤을 가능성은 있다.

## Lean 4 형식화

`lean/`에 Lean 4 + Mathlib 프로젝트가 있다. 주정리:

```lean
theorem R4_chromaticNumber : R4.chromaticNumber = 16
```

`R4`는 ℝ⁴ (`Fin 4 → ℝ`)에서 `norm24 (x - y) = 1`인 두 점을 잇는 그래프이고, `norm24 x`는 i < j에 대한 |x_i| + |x_j|의
최댓값을 4로 나눈 것이다. 아래쪽(15색 불가능)과 위쪽(16색 칠하기) 모두 형식화했다.

- 빌드: `cd lean && lake exe cache get && lake build` (Mathlib 캐시를 받은 뒤 약 2분 30초).
- 공리: `propext`, `Classical.choice`, `Quot.sound`와 `native_decide` 하나. `native_decide`는 Lean 안에서 정의하고 건전성을
  증명한 검사기를 96개 인증서에 실행하는 데만 쓴다.
- 가측 채색수와 밀도 따름정리의 ℝ⁴ 판은 형식화하지 않았다. 격자 위의 밀도 경계는 `Avoid.density`로 들어 있다.
- 자세한 설명과 파일 목록은 `lean/README.md`.

## 증명의 뼈대

전체 증명은 `note-en.md`에 있다. 요약:

1. 이산 모형 V′ = {좌표의 홀짝이 모두 같은 ℤ⁴의 점}. 노름 ½인 벡터 24개(생성원), 노름 1인 벡터 144개.
2. (기존) 거리 1을 피하는 I ⊂ V′는 "덩어리"(생성원 그래프의 클릭, 크기 1~4)들의 합이고, 덩어리의 닫힌 이웃 N[C]는 서로소다.
   |N[C]| = 25, 40, 51, 60. 사면체(4점)만 비율 15이고 나머지는 17 이상이다.
3. **(새 재료, L3)** 사면체 C₀를 하나 잡으면, C₀에서 그래프 거리 3 이내의 점을 모두 "사면체의 닫힌 이웃"들로 서로 겹치지 않게
   덮는 방법은 없다. (거리 2까지는 가능하다. 그래서 한 겹만 봐서는 안 보인다.)
4. 그러므로 사면체 덩어리마다 거리 3 이내에 "덮이지 않은 점"이나 "작은 덩어리"가 하나는 있다. 이것을 세면
   (15 + 1/848)·|I| ≤ (상자의 점 수)가 나온다.
5. k색 칠하기가 있으면 어떤 색이 상자의 1/k 이상을 차지하므로 k ≥ 15 + 1/848, 곧 k ≥ 16. 가측성은 쓰지 않는다.

## 검증 방법

필요한 것: Python 3, `python-sat` (`pip install -r requirements.txt`), C 컴파일러.

```
python3 model.py          # (L1), (L2): 생성원 24개, 단위벡터 144개, 성질 D, 덩어리 크기와 닫힌 이웃 크기
python3 colour16.py       # 16색 칠하기가 V′ 위에서 올바른지
./verify_all.sh           # (L3): 사면체 96개 전부. 약 8분 (2코어 기준)
python3 qsat.py 0 2 cadical153    # 대조: 반지름 2는 덮을 수 있음 (해를 직접 검사)
```

`verify_all.sh`가 사면체마다 하는 일:

1. `qsat.py`가 `model.py`의 정의만으로 CNF 식 Q(C₀, 3)을 만든다 (변수 78,478개, 절 516,404개). CaDiCaL로 풀면 불가능(UNSAT).
2. `mkproof.py`가 같은 CNF 파일을 다른 풀이기(Glucose 4)로 풀고 DRUP 증명을 저장한다.
3. `rupcheck.c`가 그 증명을 검사한다. 이 검사기는 풀이기 코드를 쓰지 않고 이번에 새로 짠 것이다.
   증명에 나오는 절을 하나씩 단위 전파만으로 다시 끌어내고, 빈 절에 닿으면 통과다.

결과(`verify_all.log`): 96개 모두 두 풀이기에서 UNSAT, 96개 모두 `rupcheck` 통과. 인스턴스당 증명 절 244~781개.

대조 실험:

- 반지름 2: 해가 나오고, 그 해를 직접 검사하면 단위거리 쌍 0개, 안 덮인 점 0개.
- 셋째 껍질의 덮기 절을 지우면 식이 풀리고(SAT), 이때 `rupcheck`는 같은 증명을 거부한다.
- 증명 앞부분을 잘라낸 파일도 거부한다.
- 예전에 다른 틀(CP-SAT)로 따로 짠 모형도 같은 답을 냈다(반지름 2 가능, 3 불가능; C₀ 하나에 대해서만).

`mus_targets.py`: 첫 번째 C₀에서 "덮을 수 없는 점 집합"을 줄여 보면 91점(거리 2에 64개, 거리 3에 27개)에서 멈춘다.
장애물이 아주 작지는 않다는 뜻이다.

## 파일

| 파일 | 내용 |
|---|---|
| `note-en.md` | 영문 노트. 정의, 보조정리, 증명 전체 |
| `model.py` | 이산 모형과 (L1), (L2)의 유한 확인 |
| `qsat.py` | Q(C₀, R)의 CNF 생성과 풀이 |
| `mkproof.py` | 증명을 내는 풀이기로 DRUP 증명 저장 |
| `rupcheck.c` | RUP 증명 검사기 |
| `verify_all.sh`, `verify_all.log` | 96개 전체 실행 스크립트와 그 기록 |
| `colour16.py` | 16색 칠하기 확인 |
| `mus_targets.py` | 최소 장애물 탐색(참고용) |
| `lean/` | Lean 4 형식화 (소스, 인증서 96개, 인증서 생성기) |
| `requirements.txt` | 필요한 Python 꾸러미 |
| `SHA256SUMS.txt` | 파일 해시 |
| `LICENSE` | 저작권 표시 |

## 한계와 주의

- 검토받지 않았다. 위쪽 경계(16색)와 덩어리 구조는 2019년 논문의 것이고, 새로 더한 것은 (L3)와 "엄밀한 부등호면 채색수가 결정된다"는 관찰이다.
- (L3)는 계산 결과다. 풀이기는 외부 것이지만, 인스턴스 생성기와 증명 검사기는 이 노트와 같은 손에서 나왔다.
- Lean 형식화는 `native_decide`에 기댄다(컴파일된 코드의 실행 결과를 신뢰). 커널만으로 확인한 것은 아니다.
- 같은 논법으로 Dₙ (n ≥ 5)은 안 된다. 그쪽은 클릭 경계 (3/4)·2ⁿ + n − 1이 2ⁿ − 1에 한참 못 미친다.

## 출처

- C. Bachoc, T. Bellitto, P. Moustrou, A. Pêcher, On the density of sets avoiding parallelohedron distance 1 — https://arxiv.org/abs/1708.00291
- E. Hubert, T. Metzlaff, P. Moustrou, C. Riener, Optimization of trigonometric polynomials with crystallographic symmetry and spectral bounds for set avoiding graphs — https://arxiv.org/abs/2303.09487

## 라이선스

Copyright (c) 2026 RO-BURa. All rights reserved. (`LICENSE`)
