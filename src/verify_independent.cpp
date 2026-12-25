// Independent C++17 verifier for Erdos Problem #860 CRT Hall-obstruction witnesses.
// Uses deterministic trial division primality + exact hit-offset counting.
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

static bool is_prime_trial(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (long long d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    string path = (argc > 1) ? argv[1] : "data/witnesses_860.json";
    ifstream in(path);
    if (!in) { cerr << "Cannot open " << path << "\n"; return 1; }
    string s((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());

    size_t pos = 0;
    int count = 0;
    int max_n = 0, max_h = 0;
    while ((pos = s.find("{\"tag\":", pos)) != string::npos) {
        auto get_int = [&](const string& key) -> int {
            size_t k = s.find("\"" + key + "\":", pos);
            size_t start = k + key.size() + 3;
            return stoi(s.substr(start));
        };
        int n = get_int("n");
        int W = get_int("W");
        int h_lb = get_int("h_lb");
        int S_sz = get_int("S_size");
        int T_sz = get_int("T_size");
        if (h_lb != W + 2) { cerr << "FAIL h_lb != W+2 at n=" << n << "\n"; return 10; }

        size_t pstart = s.find("\"pairs\":[", pos) + 9;
        size_t pend = s.find("]}", pstart);
        string pstr = s.substr(pstart, pend - pstart);

        unordered_set<int> primes_seen;
        unordered_set<int> hits;
        size_t i = 0;
        while ((i = pstr.find('[', i)) != string::npos) {
            size_t comma = pstr.find(',', i);
            size_t close = pstr.find(']', comma);
            int p = stoi(pstr.substr(i + 1, comma - i - 1));
            int r = stoi(pstr.substr(comma + 1, close - comma - 1));
            if (p < 2 || p > n || !is_prime_trial(p) || primes_seen.count(p)) {
                cerr << "FAIL invalid/duplicate prime p=" << p << " at n=" << n << "\n";
                return 10;
            }
            if (r < 1 || r > p) {
                cerr << "FAIL invalid residue r=" << r << " for p=" << p << "\n";
                return 10;
            }
            primes_seen.insert(p);
            for (long long x = r; x <= W; x += p) hits.insert((int)x);
            i = close + 1;
        }
        if ((int)primes_seen.size() != S_sz) {
            cerr << "FAIL |S| mismatch at n=" << n << "\n"; return 10;
        }
        if ((int)hits.size() != T_sz || (int)hits.size() >= S_sz) {
            cerr << "FAIL Hall condition at n=" << n << " |T|=" << hits.size() << " |S|=" << S_sz << "\n";
            return 10;
        }
        count++;
        if (n > max_n) { max_n = n; max_h = h_lb; }
        pos = pend + 2;
    }
    cout << "INDEPENDENT_CPP_VERIFIED count=" << count << " max_n=" << max_n << " max_h_lb=" << max_h << "\n";
    return 0;
}
